-- Prove2me | Theorems.hex_d4.hex_65.Thm_GlobalTheory_FrameRead_norm_map_le_one_of_isIntegral_int
-- name    : GlobalTheory.FrameRead.norm_map_le_one_of_isIntegral_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:41:06.919749+00:00
-- url     : https://prove2.me/theorems/d465ab3f-ce1f-546a-bd3e-73862bd01ef3
-- title:
--   Frame Read: norm map le one of is Integral int
-- statement:
--   The Frame Read construction uses the norm map le one of is Integral int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeOneIffIntegralAtPadicEmbeddingPlace.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeOneIffIntegralAtPadicEmbeddingPlace.lean#L11-L16

import Mathlib
import Definitions.hex_1d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamGApply
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_eb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeOneIffIntegralAtPadicEmbeddingPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option autoImplicit false
open GlobalTheory GlobalTheory.FrameRead

theorem GlobalTheory.FrameRead.norm_map_le_one_of_isIntegral_int {F C : Type} [CommRing F] [NormedField C] [IsUltrametricDist C] (f : F →+* C) {x : F}
    (hx : IsIntegral ℤ x) : ‖f x‖ ≤ 1 := by sorry
