-- Prove2me | Theorems.hex_9f.hex_ec.Thm_P2M_Formalism_BasicNotions_Examples__NZ_ntypesL_E0Tie_01593d850c08
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_ntypesL_E0Tie_01593d850c08
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:00:50.200308+00:00
-- url     : https://prove2.me/theorems/9fecbcb8-ca39-5a26-b1f3-b1f3e6992c2f
-- title:
--   P2 M Formalism Basic Notions Examples  NZ ntypes L E0 Tie 01593d850c08: P2 M Formalism Basic Notions Examples  NZ ntypes L E0 Tie 01593d850c08
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ ntypes L E0 Tie 01593d850c08 construction uses the P2 M Formalism Basic Notions Examples  NZ ntypes L E0 Tie 01593d850c08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeH.lean#L197-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeH.lean#L197-L208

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_ntypesL_E0Tie_01593d850c08 (ht htm) (hA : ∀ μ, what₂.eOp μ = 1) (hM : ∀ μ j, what₂.eMt μ j = 1) :
    (ntypesL H Lb what₂ h ht htm).IdempotentMatchesAction := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«ntypesL_E0Tie» := P2M_Formalism_BasicNotions_Examples__NZ_ntypesL_E0Tie_01593d850c08
