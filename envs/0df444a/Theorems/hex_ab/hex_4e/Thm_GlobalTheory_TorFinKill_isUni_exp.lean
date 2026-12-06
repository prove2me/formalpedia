-- Prove2me | Theorems.hex_ab.hex_4e.Thm_GlobalTheory_TorFinKill_isUni_exp
-- name    : GlobalTheory.TorFinKill.isUni_exp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T17:50:57.775273+00:00
-- url     : https://prove2.me/theorems/ab4ebd6e-434f-5f51-a440-c867e60c7bee
-- title:
--   Tor Fin Kill: is Uni exp
-- statement:
--   The Tor Fin Kill construction uses the is Uni exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightDerivativeNilRadicalInvariant.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightDerivativeNilRadicalInvariant.lean#L13-L20

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_d6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStableStatement
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightDerivativeNilRadicalInvariant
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
noncomputable section
open GlobalTheory GlobalTheory.TorFinKill
variable {n : ℕ} {G : Type} [Group G]

theorem GlobalTheory.TorFinKill.isUni_exp {J X : Matrix (Fin n) (Fin n) ℂ} (hJ : IsUnit J.det) (hX : IsSkew J X) :
    IsUni J (NormedSpace.exp X) := by sorry
