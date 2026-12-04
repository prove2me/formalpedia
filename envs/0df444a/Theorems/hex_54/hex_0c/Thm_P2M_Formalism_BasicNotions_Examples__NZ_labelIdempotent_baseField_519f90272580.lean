-- Prove2me | Theorems.hex_54.hex_0c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_labelIdempotent_baseField_519f90272580
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_labelIdempotent_baseField_519f90272580
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:22:15.165182+00:00
-- url     : https://prove2.me/theorems/540c9173-0942-5216-8848-33b72f8ad495
-- title:
--   P2 M Formalism Basic Notions Examples  NZ label Idempotent base Field 519f90272580: P2 M Formalism Basic Notions Examples  NZ label Idempotent base Field 519f90272580
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ label Idempotent base Field 519f90272580 construction uses the P2 M Formalism Basic Notions Examples  NZ label Idempotent base Field 519f90272580 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeH.lean#L210-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeH.lean#L210-L213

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_labelIdempotent_baseField_519f90272580 [NumberField what₂.LL] (LL0 : IntermediateField ℚ what₂.LL) (ht htm) (g) :
    what₂.embLL (((qcL H Lb what₂ h g : ℚ) : ↥LL0) : what₂.LL) = (ntypesL H Lb what₂ h ht htm).e0.coeff g := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«labelIdempotent_baseField» := P2M_Formalism_BasicNotions_Examples__NZ_labelIdempotent_baseField_519f90272580
