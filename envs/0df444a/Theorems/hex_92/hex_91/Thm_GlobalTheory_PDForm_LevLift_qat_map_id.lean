-- Prove2me | Theorems.hex_92.hex_91.Thm_GlobalTheory_PDForm_LevLift_qat_map_id
-- name    : GlobalTheory.PDForm.LevLift.qat_map_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:23:59.372453+00:00
-- url     : https://prove2.me/theorems/9291f799-6fdf-57c4-99c8-080f3c86c6d4
-- title:
--   Lev Lift: qat map id
-- statement:
--   The Lev Lift construction uses the qat map id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineFormsRestrictionAffineLiftBijective.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineFormsRestrictionAffineLiftBijective.lean#L117-L120

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_df.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourTermComplexRestrictionBijectiveCollapseStatement
import Definitions.hex_28.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoproductThickeningAffineLiftPoincareStatement
import Definitions.hex_9c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourTermComplexQuasiIsoAtFormalPropertiesStatement
import Definitions.hex_04.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineFormsRestrictionAffineLiftBijective
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.LevLift
variable (D : Data) (Λ : Lift D) (n : ℕ)
variable {D n}
variable (h : ∀ U, LevE D.κ D.t D.i (n + 1) (Λ.toE.obj U))

theorem GlobalTheory.PDForm.LevLift.qat_map_id (U : AffOp D.X) {B : Thick D.κ D.t} (f : Λ.L.obj U ⟶ B) (hf : (KK D.κ D.t).QAt f) :
    (KK D.κ D.t).QAt (Λ.L.map (𝟙 U) ≫ f) := by sorry
