-- Prove2me | Theorems.hex_d3.hex_11.Thm_GlobalTheory_PDForm_LevLift_resMap_bij
-- name    : GlobalTheory.PDForm.LevLift.resMap_bij
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:29:02.821402+00:00
-- url     : https://prove2.me/theorems/d311a81a-788f-5ccc-bec2-4240eefa05b6
-- title:
--   Lev Lift: res Map bij
-- statement:
--   The Lev Lift construction uses the res Map bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineFormsRestrictionAffineLiftBijective.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineFormsRestrictionAffineLiftBijective.lean#L122-L126

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_df.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourTermComplexRestrictionBijectiveCollapseStatement
import Definitions.hex_28.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoproductThickeningAffineLiftPoincareStatement
import Definitions.hex_9c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourTermComplexQuasiIsoAtFormalPropertiesStatement
import Definitions.hex_04.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineFormsRestrictionAffineLiftBijective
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

theorem GlobalTheory.PDForm.LevLift.resMap_bij : (KL (D := D) (n := n)).resMap (ell Λ h) |>.Bij := by sorry
