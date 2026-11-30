-- Prove2me | Theorems.hex_57.hex_d2.Thm_StudentTeacher976_Adaptivity_advised_early_stopping_oracle_iteration_on_domain
-- name    : StudentTeacher976.Adaptivity.advised_early_stopping_oracle_iteration_on_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T13:18:47.700131+00:00
-- url     : https://prove2.me/theorems/57d22cbd-7e72-50ef-9160-e12a739e7734
-- title:
--   Advised bounded-domain simulation with first-terminal stopping
-- statement:
--   Fix $i\ge0$, advised word functions $F,C\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$, a pure polynomial-time preparation returning a unary budget $T(x)$ and state $s_0(x)$, a domain $D$ and a polynomial orbit bound on $D$. Define $S(s)$ to retain $s$ when the first bit of $C(s)$ is true and otherwise apply $F$. There exists a globally clocked advised function $G$ such that, for every $x\in D$,
--
--   $$G(x)=S^{T(x)}(s_0(x))=F^j(s_0(x))\quad\text{for some }j\le T(x),$$
--
--   all earlier original states have false stopping bit, and either $j=T(x)$ or the returned state has true stopping bit. Advice depends only on the original input length. The domain need not be decidable and is not tested by the program. Only correctness on $D$ is asserted; the program has a global polynomial clock on every raw input. Zero budgets are included. This is the bounded-domain realization needed for advised known-witness simulation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21 known-witness game simulation and Algorithm1 terminal acceptance/rejection; Theorem1.4 p7 length-uniform advice. Operational bounded-domain advised simulation with terminal stopping and globally clocked realization.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Definitions.hex_0e.hex_a1.Def_StudentTeacher976_Adaptivity_OracleProtocol
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_early_stopping_oracle_iteration_on_domain (i : ℕ) (F C : Word → Word)
    (hF : InFPAdvice i F) (hC : InFPAdvice i C)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ) (D : Set Word)
    (horbit : ∀ x∈D,∀ j≤(prep x).1,(F^[j] (prep x).2).length≤B.eval x.length) :
    let S : Word → Word := fun s => if (C s).headD false then s else F s
    ∃ G : Word → Word, InFPAdvice i G ∧ ∀ x∈D,
      G x=S^[(prep x).1] (prep x).2 ∧ ∃ j≤(prep x).1,
        G x=F^[j] (prep x).2 ∧
        (j=(prep x).1 ∨ (C (F^[j] (prep x).2)).headD false=true) ∧
        ∀ k<j,(C (F^[k] (prep x).2)).headD false=false := by sorry
