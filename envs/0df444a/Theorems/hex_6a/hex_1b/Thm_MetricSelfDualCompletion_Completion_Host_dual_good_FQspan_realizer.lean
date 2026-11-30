-- Prove2me | Theorems.hex_6a.hex_1b.Thm_MetricSelfDualCompletion_Completion_Host_dual_good_FQspan_realizer
-- name    : MetricSelfDualCompletion.Completion.Host.dual_good_FQspan_realizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:55:20.212549+00:00
-- url     : https://prove2.me/theorems/6a1b62fa-aae3-568c-adea-312cb9eee7a0
-- title:
--   Explicit dual-good linear codes over a fixed field of characteristic 2 (spanning-family form)
-- statement:
--   There is a fixed finite field $K$ of characteristic $2$, of size $2^r$ (given together with an $\mathbb F_2$-linear identification $e:K\cong\mathbb F_2^r$), and constants $\delta,c>0$, such that the following family of $K$-linear codes is explicit.
--
--   There is a function $F$ on bit strings, computed by a stack-machine `Realizer` whose charge and output volume are polynomially bounded,
--   $$\mathrm{vol}(F(x))+\mathrm{time}(x)\le C(\mathrm{vol}(x)+1)^d,$$
--   and for every integer $\Delta\ge1$ there are a length $n$ and a $K$-linear code $D\le K^n$ with
--   $$\Delta\le\delta n,\qquad n\le c\,\Delta,\qquad d(D)\ge\delta n,\qquad d(D^{\perp})\ge\delta n,$$
--   where $D^\perp$ is the dual for the standard dot product on $K^n$ and $d(\cdot)$ is the minimum Hamming distance (over $K$). Moreover $D$ is spanned by vectors $B_1,\dots,B_k\in K^n$ such that on the unary input $\Delta$ the function $F$ outputs the $k\times nr$ binary matrix obtained from $B$ by writing each entry in bits via $e$.
--
--   This is the field-level form of the explicit host family needed for Proposition 7: a binary family with good distance and good dual distance follows by taking binary images of $D$ with respect to an $\mathbb F_2$-spanning family of $K$, since the dual of such an image is the image of $D^\perp$ with respect to the trace-dual spanning family. Over a fixed field such families come from self-dual algebraic-geometry codes on the Garcia–Stichtenoth tower.
--
--   This is the same statement as `dual_good_FQ_realizer` except that the output rows are only required to span $D$ (they need not be linearly independent); a basis of the binary image can be extracted afterwards by Gaussian elimination over $\mathbb F_2$.
-- source:
--   STOC 2027 submission #5, Proposition 7 host family (§5); the F_Q-linear layer of Shpilka 2009 (Constructions of quantum codes, Thm 3 via self-dual AG codes on the Garcia–Stichtenoth tower) — binary images via trace-dual bases: MacWilliams–Sloane Ch. 10 §5

import Mathlib
import Definitions.hex_1c.hex_7a.Def_OAIThreeMachineSched01
import Definitions.hex_d3.hex_b8.Def_MetricSelfDualCompletion_Completion_Encoding
import Definitions.hex_d5.hex_c9.Def_MetricSelfDualCompletion_Completion_Host_FieldCodes

namespace MetricSelfDualCompletion.Completion.Host
open OAI.ThreeMachine.StackCompiler
theorem dual_good_FQspan_realizer :
    ∃ (r : ℕ) (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Module (ZMod 2) K) (e : K ≃ₗ[ZMod 2] (Fin r → ZMod 2)),
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
    ∃ (F : List Bool → List Bool) (R : Realizer F),
      (∃ C d : ℕ, ∀ xs, volume (F xs) + R.time xs ≤ C * (volume xs + 1) ^ d) ∧
      ∀ Δ : ℕ, 1 ≤ Δ →
        ∃ (n : ℕ) (D : Submodule K (Fin n → K)),
          (Δ : ℝ) ≤ δ * n ∧ (n : ℝ) ≤ c * Δ ∧
          HasMinDistK D (δ * n) ∧ HasMinDistK (codeDualK D) (δ * n) ∧
          ∃ (k : ℕ) (B : Fin k → Fin n → K),
            Submodule.span K (Set.range B) = D ∧
            F (encNat Δ) = encMatrix (flatK e B) := by sorry
end MetricSelfDualCompletion.Completion.Host
