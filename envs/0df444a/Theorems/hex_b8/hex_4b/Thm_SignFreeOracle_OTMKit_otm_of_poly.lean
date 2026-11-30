-- Prove2me | Theorems.hex_b8.hex_4b.Thm_SignFreeOracle_OTMKit_otm_of_poly
-- name    : SignFreeOracle.OTMKit.otm_of_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:58:32.091792+00:00
-- url     : https://prove2.me/theorems/b84be9cd-9d90-40f3-8d39-abf596d1077e
-- title:
--   Polynomial-time stack programs give oracle Turing machines
-- statement:
--   **Polynomial-time stack programs yield oracle Turing machines.**
--
--   Let $f:\{0,1\}^*\to\{0,1\}^*$ be a function on bit strings that is computable in polynomial time in the stack-language model of the OAI rational-hitting library (the predicate $\mathrm{Poly}$ on functions $\mathrm{BitWord}\to\mathrm{BitWord}$). Then there are an oracle Turing machine $M$ (in the two-tape model `QAdvFew.PoQOracle.OTM`) and a polynomial $p\in\mathbb N[X]$ such that, for every oracle $O$ and every input $x\in\{0,1\}^*$,
--
--   $$
--   M^O(x)\ \text{has halted after } p(|x|)\ \text{steps, and its output tape then reads } f(x).
--   $$
--
--   The machine never needs to query its oracle, so the conclusion holds uniformly in $O$.
--
--   This transfer lemma lets polynomial-time computability, established conveniently in the compositional stack language, be used wherever the platform's complexity classes demand an explicit oracle Turing machine, e.g. for the uniformity condition of circuit families or for efficiently computable thresholds.
--
--   **Formalization Note** "Halted after $p(|x|)$ steps" is expressed as `M.result O x (p.eval x.length) ≠ none`, and the output is `M.output O x (p.eval x.length)`.
-- source:
--   Standard simulation; OAI stack-language Poly framework (Definitions Def_OAIQWRHT000-004) and QAdvFew.PoQOracle.OTM; used for uniformity in Hamoudi-Le Borgne-Teganahally Sridhara, Quantum Advantage with Sign-Free Proofs, Sec. 2 (definitions of MA/StoqMA)

import Definitions.hex_21.hex_d2.Def_QAdvFew_PoQOracle_OTM
import Definitions.hex_23.hex_d0.Def_OAIQWRHT004

set_option autoImplicit false

namespace SignFreeOracle.OTMKit

open QAlgorithms.Complexity QAdvFew.PoQOracle OAI.RationalHitting.StackLanguage

theorem otm_of_poly (f : Str → Str) (hf : OAI.RationalHitting.StackLanguage.Poly (fun w : BitWord => (⟨f w.val⟩ : BitWord))) :
    ∃ (M : OTM) (p : Polynomial ℕ), ∀ (O : Oracle) (x : Str),
      M.result O x (p.eval x.length) ≠ none ∧ M.output O x (p.eval x.length) = f x := by sorry

end SignFreeOracle.OTMKit
