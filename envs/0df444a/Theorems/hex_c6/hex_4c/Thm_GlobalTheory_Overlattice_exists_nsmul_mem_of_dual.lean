-- Prove2me | Theorems.hex_c6.hex_4c.Thm_GlobalTheory_Overlattice_exists_nsmul_mem_of_dual
-- name    : GlobalTheory.Overlattice.exists_nsmul_mem_of_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:29:46.257105+00:00
-- url     : https://prove2.me/theorems/c64c9d72-6e36-58e6-b5cb-2cc352c18141
-- title:
--   Overlattice: exists nsmul mem of dual
-- statement:
--   The Overlattice construction uses the exists nsmul mem of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnimodularOverlatticeRiemannForm.lean#L107-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnimodularOverlatticeRiemannForm.lean#L107-L173

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_54.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnimodularOverlatticeRiemannForm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Overlattice

theorem GlobalTheory.Overlattice.exists_nsmul_mem_of_dual {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.IsHermitian)
    (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re) (Λ : Submodule ℤ (Fin g → ℂ))
    [DiscreteTopology Λ] (hsp : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤)
    (hint : ∀ a ∈ Λ, ∀ b ∈ Λ, ∃ n : ℤ, imForm Hm a b = n) :
    ∃ N : ℕ, 0 < N ∧ ∀ x, (∀ l ∈ Λ, ∃ n : ℤ, imForm Hm x l = n) → N • x ∈ Λ := by sorry
