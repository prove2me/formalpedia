-- Prove2me | Theorems.hex_85.hex_2a.Thm_GlobalTheory_CyclotomicQExpansion_qD_sub
-- name    : GlobalTheory.CyclotomicQExpansion.qD_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:42:24.491024+00:00
-- url     : https://prove2.me/theorems/852a2130-eb88-4c0a-9fea-857d7ff64619
-- title:
--   Cyclotomic QExpansion: q D sub
-- statement:
--   The Cyclotomic QExpansion construction uses the q D sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesQDerivativeSubstUpperTriangular.lean#L6-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesQDerivativeSubstUpperTriangular.lean#L6-L21

import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_73.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesQDerivativeSubstUpperTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion
open GlobalTheory GlobalTheory.CyclotomicQExpansion

theorem GlobalTheory.CyclotomicQExpansion.qD_sub (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (a b d : ℚ) (hk : 0 < a / d)
    (φ : HahnSeries ℚ Ω) :
    qD (sub ε a b d φ) = HahnSeries.C (algebraMap ℚ Ω (a / d)) * sub ε a b d (qD φ) := by sorry
