-- Prove2me | Theorems.hex_9b.hex_72.Thm_P2M_Formalism_BasicNotions_Examples__card_word_le_7375fd47b2b3
-- name    : P2M_Formalism_BasicNotions_Examples__card_word_le_7375fd47b2b3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:07.76283+00:00
-- url     : https://prove2.me/theorems/9b7268a0-0c79-5285-8a6a-f046832d8117
-- title:
--   P2 M Formalism Basic Notions Examples  card word le 7375fd47b2b3: P2 M Formalism Basic Notions Examples  card word le 7375fd47b2b3
-- statement:
--   The P2 M Formalism Basic Notions Examples  card word le 7375fd47b2b3 construction uses the P2 M Formalism Basic Notions Examples  card word le 7375fd47b2b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/CodeRecordDiscriminantLevel.lean#L453-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/CodeRecordDiscriminantLevel.lean#L453-L454

import Definitions.hex_90.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwistRecordRowDimensionZero
import Definitions.hex_78.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_CodeRecordDiscriminantLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain

theorem P2M_Formalism_BasicNotions_Examples__card_word_le_7375fd47b2b3 (D : D7) : Fintype.card D.what₂.Word ≤ 2 ^ (D.R.k - 2) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«card_word_le» := P2M_Formalism_BasicNotions_Examples__card_word_le_7375fd47b2b3
