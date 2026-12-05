-- Prove2me | Theorems.hex_bf.hex_99.Thm_GlobalTheory_TorFin_RightTr_isUni_exp
-- name    : GlobalTheory.TorFin.RightTr.isUni_exp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:16:36.303195+00:00
-- url     : https://prove2.me/theorems/bf998d0a-3111-5a6e-b7d2-220a9d19e35a
-- title:
--   Right Tr: is Uni exp
-- statement:
--   The Right Tr construction uses the is Uni exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightTranslationIntertwinesLie.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightTranslationIntertwinesLie.lean#L11-L18

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_4e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationIntertwinesLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.RightTr
variable {n : ℕ} {G : Type} [Group G] {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G}

theorem GlobalTheory.TorFin.RightTr.isUni_exp (hJ : IsUnit J.det) {X : Matrix (Fin n) (Fin n) ℂ} (hX : IsSkew J X) :
    IsUni J (NormedSpace.exp X) := by sorry
