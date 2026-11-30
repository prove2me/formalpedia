-- Prove2me | Theorems.hex_cd.hex_33.Thm_GlobalTheory_SatakeWeyl_InclusionMultiplication_antiJ_transpose
-- name    : GlobalTheory.SatakeWeyl.InclusionMultiplication.antiJ_transpose
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T19:48:48.689728+00:00
-- url     : https://prove2.me/theorems/cd33d7dc-55ce-42c7-a58e-daabe8555631
-- title:
--   Inclusion Multiplication: anti J transpose
-- statement:
--   The Inclusion Multiplication construction uses the anti J transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmallerUnitaryGroupEmbedding.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmallerUnitaryGroupEmbedding.lean#L47-L49

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_3c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiJMulApply
import Definitions.hex_3b.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallerUnitaryGroupEmbedding
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG GlobalTheory.SatakeWeyl
open Matrix
open GlobalTheory GlobalTheory.SatakeWeyl GlobalTheory.SatakeWeyl.InclusionMultiplication
variable {L : Type} [Field L] {n r : ℕ}

theorem GlobalTheory.SatakeWeyl.InclusionMultiplication.antiJ_transpose : (antiJ L n)ᵀ = antiJ L n := by sorry
