-- Prove2me | Theorems.hex_ae.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_labelNewtypes_idempotent_ne_zero_0485ebb6932f
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_labelNewtypes_idempotent_ne_zero_0485ebb6932f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:36.113005+00:00
-- url     : https://prove2.me/theorems/ae4d987d-1e71-58e4-9c85-e4f6592ee459
-- title:
--   P2 M Formalism Basic Notions Examples  NZ label Newtypes idempotent ne zero 0485ebb6932f: P2 M Formalism Basic Notions Examples  NZ label Newtypes idempotent ne zero 0485ebb6932f
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ label Newtypes idempotent ne zero 0485ebb6932f construction uses the P2 M Formalism Basic Notions Examples  NZ label Newtypes idempotent ne zero 0485ebb6932f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeH.lean#L194-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeH.lean#L194-L195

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_labelNewtypes_idempotent_ne_zero_0485ebb6932f (ht htm) : (ntypesL H Lb what₂ h ht htm).e0 ≠ 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«labelNewtypes_idempotent_ne_zero» := P2M_Formalism_BasicNotions_Examples__NZ_labelNewtypes_idempotent_ne_zero_0485ebb6932f
