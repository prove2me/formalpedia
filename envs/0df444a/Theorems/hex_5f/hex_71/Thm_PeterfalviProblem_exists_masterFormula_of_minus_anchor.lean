-- Prove2me | Theorems.hex_5f.hex_71.Thm_PeterfalviProblem_exists_masterFormula_of_minus_anchor
-- name    : PeterfalviProblem.exists_masterFormula_of_minus_anchor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:41:15.727118+00:00
-- url     : https://prove2.me/theorems/5f715672-faa7-5b05-b24a-0d1123ec4859
-- title:
--   Peterfalvi Problem: exists master Formula of minus anchor
-- statement:
--   **The master formula, from an anchor with a non-square ratio `ρ₀ ≠ -1`.** Suppose that the
--   anchor edge is not a collision, that its ratio `ρ₀` is not a square, and that `ρ₀ ≠ -1`. Then the
--   master formula holds. The exchange relation of any edge with the anchor has `b₃ = false`. Its two
--   weights form a `2 × 2` system with determinant `Δ₀^{2e} - Δ₁^{2e} ≠ 0`. The solution is the
--   master formula with the constants `(K(a) Δ₀ᵉ - K(b) Δ₁ᵉ) / (Δ₀^{2e} - Δ₁^{2e})` and
--   `(K(a) Δ₁ᵉ - K(b) Δ₀ᵉ) / (Δ₀^{2e} - Δ₁^{2e})`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/MasterFormula.lean#L387-L501
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/MasterFormula.lean#L387-L501

import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Definitions.hex_89.hex_58.Def_PeterfalviProblem_Proof_MasterFormula
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.exists_masterFormula_of_minus_anchor (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {a₀ a₁ b₀ b₁ : normOneUnits p q}
    (haa : normOneVal a₀ = normOneVal a₁ + 1) (hbb : normOneVal b₀ = normOneVal b₁ + 1)
    (hneA : normOneVal a₀ ≠ normOneVal b₀)
    (hcollA : normOneVal b₀ ^ e - normOneVal a₀ ^ e
      ≠ normOneVal b₁ ^ e - normOneVal a₁ ^ e)
    (hantiA : normOneVal b₁ ^ e - normOneVal a₁ ^ e
      ≠ -(normOneVal b₀ ^ e - normOneVal a₀ ^ e))
    (hanchor : IsSquare (-((normOneVal b₁ ^ e - normOneVal a₁ ^ e)
      * (normOneVal b₀ ^ e - normOneVal a₀ ^ e)⁻¹))) :
    ∃ lamP lamM : GaloisField p q, MasterFormula e lamP lamM := by sorry
