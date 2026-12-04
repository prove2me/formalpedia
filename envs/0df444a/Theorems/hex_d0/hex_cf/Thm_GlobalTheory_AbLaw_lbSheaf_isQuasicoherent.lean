-- Prove2me | Theorems.hex_d0.hex_cf.Thm_GlobalTheory_AbLaw_lbSheaf_isQuasicoherent
-- name    : GlobalTheory.AbLaw.lbSheaf.isQuasicoherent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:14:20.343755+00:00
-- url     : https://prove2.me/theorems/d0cf6635-b79a-500d-ad72-100c541c5b85
-- title:
--   lb Sheaf: is Quasicoherent
-- statement:
--   The lb Sheaf construction uses the is Quasicoherent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/ExistsIsLocallyFreeDataUnique.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/ExistsIsLocallyFreeDataUnique.lean#L30-L30

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory.LB
variable {X X' : Scheme.{0}}
open GlobalTheory.AbLaw.lbSheaf
variable {M M' : LB X} {V W : X.Opens}

theorem GlobalTheory.AbLaw.lbSheaf.isQuasicoherent (hM : M.IsLB) : (lbSheaf M).IsQuasicoherent := by sorry
