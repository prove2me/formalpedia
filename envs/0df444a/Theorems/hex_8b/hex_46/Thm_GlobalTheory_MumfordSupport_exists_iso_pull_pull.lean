-- Prove2me | Theorems.hex_8b.hex_46.Thm_GlobalTheory_MumfordSupport_exists_iso_pull_pull
-- name    : GlobalTheory.MumfordSupport.exists_iso_pull_pull
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:56:52.209489+00:00
-- url     : https://prove2.me/theorems/8b469ba4-5e8d-5da5-80c6-109e5f6b1188
-- title:
--   Mumford Support: exists iso pull pull
-- statement:
--   The Mumford Support construction uses the exists iso pull pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MumfordBundleCechFiniteVanishesOffOrigin.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MumfordBundleCechFiniteVanishesOffOrigin.lean#L21-L25

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_88.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulHomologyEqZeroOfAcyclicFibre
import Definitions.hex_43.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCoverStatement
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MumfordBundleFibreCechAcyclicOffOriginStatement
import Definitions.hex_7d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MumfordBundleCechFiniteVanishesOffOrigin
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.MumfordSupport
open ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.MumfordSupport.exists_iso_pull_pull {X Y Z : Scheme.{0}} {L : LB X} (hL : L.IsLB) (a : Y ⟶ X) (b : Z ⟶ Y) :
    ∃ w : LB.Iso ((L.pull a).pull b) (L.pull (b ≫ a)), w.IsGen := by sorry
