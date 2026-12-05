-- Prove2me | Theorems.hex_a0.hex_e4.Thm_GlobalTheory_TorFin_RightTr_isSkew_conj_of
-- name    : GlobalTheory.TorFin.RightTr.isSkew_conj_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:55:24.537417+00:00
-- url     : https://prove2.me/theorems/a0e4956c-217f-5468-a053-a1935565d0eb
-- title:
--   Right Tr: is Skew conj of
-- statement:
--   The Right Tr construction uses the is Skew conj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightTranslationIntertwinesLie.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightTranslationIntertwinesLie.lean#L29-L35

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

theorem GlobalTheory.TorFin.RightTr.isSkew_conj_of {u Z W : Matrix (Fin n) (Fin n) ℂ} (hu : IsUni J u) (h : W * u = u * Z) :
    uᴴ * (Wᴴ * J + J * W) * u = Zᴴ * J + J * Z := by sorry
