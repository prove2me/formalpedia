-- Prove2me | Theorems.hex_d2.hex_8d.Thm_P2M_LateralTheory_EtaleFoundations_awleib_leib__2db425a6b24b
-- name    : P2M_LateralTheory_EtaleFoundations_awleib_leib__2db425a6b24b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:06.646055+00:00
-- url     : https://prove2.me/theorems/d28d069b-5d1d-5816-a189-429b307e55db
-- title:
--   P2 M Lateral Theory Etale Foundations awleib leib  2db425a6b24b: P2 M Lateral Theory Etale Foundations awleib leib  2db425a6b24b
-- statement:
--   The P2 M Lateral Theory Etale Foundations awleib leib  2db425a6b24b construction uses the P2 M Lateral Theory Etale Foundations awleib leib  2db425a6b24b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCochainDifferentialEvaluationDegreeZero.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCochainDifferentialEvaluationDegreeZero.lean#L59-L65

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_98.hex_63.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupCochainExistsForPairing
import Definitions.hex_6c.hex_06.Def_Development_EtaleCohomology_TateTwists_EtaleCochainDifferentialEvaluationDegreeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem P2M_LateralTheory_EtaleFoundations_awleib_leib__2db425a6b24b {R : Type} [CommRing R] {I J K : Cx R} (μ : Pair I J K) (U : Scheme.{0})
    (s t w s' t' w' : ℤ) (h : s + t = w) (hs : s + 1 = s') (ht : t + 1 = t') (hw : w + 1 = w')
    (h1 : s' + t = w') (h2 : s + t' = w') (a : Sec (I.X s) U) (b : Sec (J.X t) U) :
    Sec.map (K.d w w') (μ.mul U s t w h a b) = μ.mul U s' t w' h1 (Sec.map (I.d s s') a) b +
      s.negOnePow • μ.mul U s t' w' h2 a (Sec.map (J.d t t') b) := by sorry

alias «LateralTheory».«EtaleFoundations».«awleib_leib'» := P2M_LateralTheory_EtaleFoundations_awleib_leib__2db425a6b24b
