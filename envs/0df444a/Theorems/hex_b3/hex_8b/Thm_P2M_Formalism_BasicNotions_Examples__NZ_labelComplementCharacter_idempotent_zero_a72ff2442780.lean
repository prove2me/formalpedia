-- Prove2me | Theorems.hex_b3.hex_8b.Thm_P2M_Formalism_BasicNotions_Examples__NZ_labelComplementCharacter_idempotent_zero_a72ff2442780
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_labelComplementCharacter_idempotent_zero_a72ff2442780
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:52.949602+00:00
-- url     : https://prove2.me/theorems/b38ba571-f163-5fc6-bab9-66da1ea03645
-- title:
--   P2 M Formalism Basic Notions Examples  NZ label Complement Character idempotent zero a72ff2442780: P2 M Formalism Basic Notions Examples  NZ label Complement Character idempotent zero a72ff2442780
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ label Complement Character idempotent zero a72ff2442780 construction uses the P2 M Formalism Basic Notions Examples  NZ label Complement Character idempotent zero a72ff2442780 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeO.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeO.lean#L52-L60

import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
import Definitions.hex_0f.hex_51.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitDivisorGood
import Definitions.hex_73.hex_04.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeO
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
variable {R : Ranks} (H : Host R) (Lb : Lbl H) (what₂ : Rows.Data R) (h : NHyp H what₂)

theorem P2M_Formalism_BasicNotions_Examples__NZ_labelComplementCharacter_idempotent_zero_a72ff2442780 (ht : THyp H) : labelComplementCharacter H Lb what₂ h ht ⟨e0L H Lb what₂ h ℂ, labelIdempotent_mem_center H Lb what₂ h⟩ = 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«labelComplementCharacter_idempotent_zero» := P2M_Formalism_BasicNotions_Examples__NZ_labelComplementCharacter_idempotent_zero_a72ff2442780
