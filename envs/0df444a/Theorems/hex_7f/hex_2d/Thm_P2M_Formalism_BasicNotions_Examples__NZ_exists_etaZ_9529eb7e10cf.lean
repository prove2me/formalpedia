-- Prove2me | Theorems.hex_7f.hex_2d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_exists_etaZ_9529eb7e10cf
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_exists_etaZ_9529eb7e10cf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:07.856845+00:00
-- url     : https://prove2.me/theorems/7f2de6f8-e335-537a-b3be-ef10a0542906
-- title:
--   P2 M Formalism Basic Notions Examples  NZ exists eta Z 9529eb7e10cf: P2 M Formalism Basic Notions Examples  NZ exists eta Z 9529eb7e10cf
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ exists eta Z 9529eb7e10cf construction uses the P2 M Formalism Basic Notions Examples  NZ exists eta Z 9529eb7e10cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeL.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeL.lean#L16-L27

import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
import Definitions.hex_9a.hex_91.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions NumberField IsDedekindDomain Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R)

theorem P2M_Formalism_BasicNotions_Examples__NZ_exists_etaZ_9529eb7e10cf (ht : THyp H) (k : Fin 2) : ∃ x, etaZ H k x = -1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«exists_etaZ» := P2M_Formalism_BasicNotions_Examples__NZ_exists_etaZ_9529eb7e10cf
