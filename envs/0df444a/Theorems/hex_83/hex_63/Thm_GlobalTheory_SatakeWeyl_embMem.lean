-- Prove2me | Theorems.hex_83.hex_63.Thm_GlobalTheory_SatakeWeyl_embMem
-- name    : GlobalTheory.SatakeWeyl.embMem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T19:47:06.955063+00:00
-- url     : https://prove2.me/theorems/8363c6bb-a66c-4a92-b936-18390ef152c5
-- title:
--   Satake Weyl: emb Mem
-- statement:
--   The Satake Weyl construction uses the emb Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallerUnitaryEmbeddingPreservesIntegralParts.lean#L9-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallerUnitaryEmbeddingPreservesIntegralParts.lean#L9-L42

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_3c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiJMulApply
import Definitions.hex_17.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallerUnitaryEmbeddingPreservesIntegralParts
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
open GlobalTheory GlobalTheory.SatakeWeyl

theorem GlobalTheory.SatakeWeyl.embMem : EmbMem := by sorry
