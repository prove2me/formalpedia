-- Prove2me | Theorems.hex_81.hex_80.Thm_GlobalTheory_Mem_Pre_zOf_norm
-- name    : GlobalTheory.Mem.Pre.zOf_norm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:54:54.565912+00:00
-- url     : https://prove2.me/theorems/8180759f-32c4-4a96-b2a1-3d6538808f82
-- title:
--   Pre: z Of norm
-- statement:
--   The Pre construction uses the z Of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/RootOfUnityEightQMemCoeffGaloisSubfield.lean#L219-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/RootOfUnityEightQMemCoeffGaloisSubfield.lean#L219-L228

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

theorem GlobalTheory.Mem.Pre.zOf_norm (u : B.Word) :
    letI := B.host.cmStar; (B.sp.X B.R.m).hT (B.zOf u) (B.zOf u) = (B.T u : B.host.E) := by sorry
