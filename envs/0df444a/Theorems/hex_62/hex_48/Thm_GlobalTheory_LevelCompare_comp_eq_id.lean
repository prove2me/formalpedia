-- Prove2me | Theorems.hex_62.hex_48.Thm_GlobalTheory_LevelCompare_comp_eq_id
-- name    : GlobalTheory.LevelCompare.comp_eq_id
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:29:17.405257+00:00
-- url     : https://prove2.me/theorems/6248b788-529c-5542-a2a9-882e3c0176e0
-- title:
--   Level Compare: comp eq id
-- statement:
--   The Level Compare construction uses the comp eq id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SimilitudesCorrespond.lean#L230-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SimilitudesCorrespond.lean#L230-L237

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}

theorem GlobalTheory.LevelCompare.comp_eq_id {f f' : ℕ → D.La →ₗ[𝓞 E] D.La} {φ φ' : Lhat D →ₗ[Zhat] Lhat D}
    (h : ∀ n, 0 < n → ∀ a, φ (1 ⊗ₜ a) - 1 ⊗ₜ f n a ∈ mulSub D n)
    (h' : ∀ n, 0 < n → ∀ a, φ' (1 ⊗ₜ a) - 1 ⊗ₜ f' n a ∈ mulSub D n)
    (e : ∀ n, 0 < n → ∀ a, D.ModN n (f n (f' n a) - a)) : φ ∘ₗ φ' = LinearMap.id := by sorry
