-- Prove2me | Theorems.hex_56.hex_0e.Thm_GlobalTheory_AbLaw_SecOnR_isLocalizedModule_restrict
-- name    : GlobalTheory.AbLaw.SecOnR.isLocalizedModule_restrict
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:06:53.362877+00:00
-- url     : https://prove2.me/theorems/560ef9d4-6c5b-5238-a1e1-d75316214d1a
-- title:
--   Sec On R: is Localized Module restrict
-- statement:
--   The Sec On R construction uses the is Localized Module restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/IsLocalizedModuleResBasicOpenOfQcqs.lean#L162-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/IsLocalizedModuleResBasicOpenOfQcqs.lean#L162-L168

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
open GlobalTheory.AbLaw.SecOnR
variable (f : X ⟶ Spec (CommRingCat.of R)) {M : LB X} {V W : X.Opens}

theorem GlobalTheory.AbLaw.SecOnR.isLocalizedModule_restrict (hM : M.IsLB) (hV : IsCompact (V : Set X))
    (hV' : IsQuasiSeparated (V : Set X)) (r : R) (h : W ≤ V) (hW : W = X.basicOpen (cst f V r)) :
    IsLocalizedModule.Away r (restrict f M h) := by sorry
