-- Prove2me | Theorems.hex_6d.hex_b0.Thm_UpperTheory_Gal_CertificateRingHomMap_wop_add
-- name    : UpperTheory.Gal.CertificateRingHomMap.wop_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:38:28.886164+00:00
-- url     : https://prove2.me/theorems/6db02e39-a6ac-5c9d-8a6a-bd870e46cb82
-- title:
--   Certificate Ring Hom Map: wop add
-- statement:
--   The Certificate Ring Hom Map construction uses the wop add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/MapWopWmap.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/MapWopWmap.lean#L20-L21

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

theorem UpperTheory.Gal.CertificateRingHomMap.wop_add (T : J → A) (s t : List J →₀ F) : wop T (s + t) = wop T s + wop T t := by sorry
