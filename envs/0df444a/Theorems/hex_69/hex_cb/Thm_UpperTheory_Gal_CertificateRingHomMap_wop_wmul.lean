-- Prove2me | Theorems.hex_69.hex_cb.Thm_UpperTheory_Gal_CertificateRingHomMap_wop_wmul
-- name    : UpperTheory.Gal.CertificateRingHomMap.wop_wmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:22.944497+00:00
-- url     : https://prove2.me/theorems/69cb0f1c-38d0-5aec-9a58-143fbe3b37b5
-- title:
--   Certificate Ring Hom Map: wop wmul
-- statement:
--   The Certificate Ring Hom Map construction uses the wop wmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/MapWopWmap.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/MapWopWmap.lean#L35-L39

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_36.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_MapWopWmap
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

theorem UpperTheory.Gal.CertificateRingHomMap.wop_wmul (T : J → A) (s t : List J →₀ F) : wop T (wmul s t) = wop T s * wop T t := by sorry
