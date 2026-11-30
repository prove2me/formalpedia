-- Prove2me | Theorems.hex_a3.hex_06.Thm_GlobalTheory_MaxCusp_zmat_unitary
-- name    : GlobalTheory.MaxCusp.zmat_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T13:40:44.797902+00:00
-- url     : https://prove2.me/theorems/a30673f5-d0ee-5f1f-8568-9e14352c4922
-- title:
--   Max Cusp: zmat unitary
-- statement:
--   The Max Cusp construction uses the zmat unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsHermOfMemLZ.lean#L171-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsHermOfMemLZ.lean#L171-L190

import Mathlib
import Definitions.hex_0f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientSupportHolds
import Definitions.hex_45.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FixedPointImaginarySpan
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Theorems.hex_cf.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_zmat_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : Data E r)

theorem GlobalTheory.MaxCusp.zmat_unitary (u : Fin d → Fin r → E) (hu : ∀ i k, herm X.Gm (u i) (u k) = 0)
    (b : X.Ψ → Fin d → Fin d → ℂ) (hb : IsHerm b) (τ : X.Ψ) (v w : Fin r → ℂ) :
    hermC τ.1 X.Gm (zmat X u b τ *ᵥ v) (zmat X u b τ *ᵥ w) = hermC τ.1 X.Gm v w := by sorry
