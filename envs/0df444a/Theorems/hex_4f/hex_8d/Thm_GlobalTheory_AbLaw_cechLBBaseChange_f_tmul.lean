-- Prove2me | Theorems.hex_4f.hex_8d.Thm_GlobalTheory_AbLaw_cechLBBaseChange_f_tmul
-- name    : GlobalTheory.AbLaw.cechLBBaseChange_f_tmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:06:53.520081+00:00
-- url     : https://prove2.me/theorems/4f8d7f6d-c5ee-57d2-af39-fe8aa1ee9074
-- title:
--   Ab Law: cech LBBase Change f tmul
-- statement:
--   The Ab Law construction uses the cech LBBase Change f tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/IsLocalizedModuleResBasicOpenOfQcqs.lean#L359-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/IsLocalizedModuleResBasicOpenOfQcqs.lean#L359-L361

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
variable {κ : Type} {f : X ⟶ Spec (CommRingCat.of R)} {f' : X' ⟶ Spec (CommRingCat.of R')}
  {π : X' ⟶ X} (M : LB X) (D : κ → X.Opens)
variable {g : R →+* R'}
open ChangeOfRings

theorem GlobalTheory.AbLaw.cechLBBaseChange_f_tmul [LinearOrder κ] (w : π ≫ f = f' ≫ Spec.map (CommRingCat.ofHom g))
    (p : ℕ) (c : R') (x : (cechLB f M D).X p) (s : {s : Finset κ // s.card = p + 1}) :
    ((cechLBBaseChange M D w).f p).hom (c ⊗ₜ[R,g] x) s = c • secCubePull M D w s.1 (x s) := by sorry
