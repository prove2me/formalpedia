-- Prove2me | Theorems.hex_62.hex_e2.Thm_UpperTheory_Gal_CertificateRingHomMap_wop_single
-- name    : UpperTheory.Gal.CertificateRingHomMap.wop_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:38:39.069311+00:00
-- url     : https://prove2.me/theorems/62e2b97a-11c2-5b38-9d6a-8c83389dd8fa
-- title:
--   Certificate Ring Hom Map: wop single
-- statement:
--   The Certificate Ring Hom Map construction uses the wop single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/MapWopWmap.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/MapWopWmap.lean#L23-L24

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_36.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_MapWopWmap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Gal UpperTheory.Gal.CertificateRingHomMap
open Module
universe u v
variable {F A J : Type*} [CommSemiring F] [Semiring A] [Algebra F A]

theorem UpperTheory.Gal.CertificateRingHomMap.wop_single (T : J → A) (w : List J) (c : F) : wop T (Finsupp.single w c) = c • (w.map T).prod := by sorry
