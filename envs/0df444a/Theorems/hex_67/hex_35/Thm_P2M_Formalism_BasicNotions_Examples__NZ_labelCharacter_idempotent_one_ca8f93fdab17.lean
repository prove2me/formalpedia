-- Prove2me | Theorems.hex_67.hex_35.Thm_P2M_Formalism_BasicNotions_Examples__NZ_labelCharacter_idempotent_one_ca8f93fdab17
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_labelCharacter_idempotent_one_ca8f93fdab17
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:22:13.159206+00:00
-- url     : https://prove2.me/theorems/673534fb-f61c-56e5-b14e-ea17db397363
-- title:
--   P2 M Formalism Basic Notions Examples  NZ label Character idempotent one ca8f93fdab17: P2 M Formalism Basic Notions Examples  NZ label Character idempotent one ca8f93fdab17
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ label Character idempotent one ca8f93fdab17 construction uses the P2 M Formalism Basic Notions Examples  NZ label Character idempotent one ca8f93fdab17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeH.lean#L130-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeH.lean#L130-L131

import Definitions.hex_d6.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeF
import Definitions.hex_f8.hex_c8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeG
import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R)
variable {H} (Lb : Lbl H)
variable (H) (what₂ : Rows.Data R) (h : NHyp H what₂)

theorem P2M_Formalism_BasicNotions_Examples__NZ_labelCharacter_idempotent_one_ca8f93fdab17 (ht : THyp H) : omL H Lb what₂ h ht ⟨_, labelIdempotent_mem_center H Lb what₂ h⟩ = 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«labelCharacter_idempotent_one» := P2M_Formalism_BasicNotions_Examples__NZ_labelCharacter_idempotent_one_ca8f93fdab17
