-- Prove2me | Theorems.hex_83.hex_f8.Thm_GlobalTheory_Mem_Pre_auxiliary_frame_exists
-- name    : GlobalTheory.Mem.Pre.auxiliary_frame_exists
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:52:27.883596+00:00
-- url     : https://prove2.me/theorems/83f88a7f-fa6b-53ba-af29-0a67565edc94
-- title:
--   Pre: auxiliary frame exists
-- statement:
--   The Pre construction uses the auxiliary frame exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/RootOfUnityEightQMemCoeffGaloisSubfield.lean#L164-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/RootOfUnityEightQMemCoeffGaloisSubfield.lean#L164-L169

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
attribute [instance] Pre.wordFin
open GlobalTheory.Mem.Pre
variable (B : Pre)

theorem GlobalTheory.Mem.Pre.auxiliary_frame_exists : letI := B.host.cmStar; ∀ j, j < B.R.m → HasHyperbolicAuxiliaryFrame B.sp j := by sorry
