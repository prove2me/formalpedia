-- Prove2me | Theorems.hex_b5.hex_51.Thm_GlobalTheory_Mem_Pre_eight_mul_dvd_ramOrder
-- name    : GlobalTheory.Mem.Pre.eight_mul_dvd_ramOrder
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:20:04.707737+00:00
-- url     : https://prove2.me/theorems/b551a6e7-b4f6-5e39-9bc5-bb94f9d873b7
-- title:
--   Pre: eight mul dvd ram Order
-- statement:
--   The Pre construction uses the eight mul dvd ram Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/RootOfUnityEightQMemCoeffGaloisSubfield.lean#L247-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/RootOfUnityEightQMemCoeffGaloisSubfield.lean#L247-L248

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

theorem GlobalTheory.Mem.Pre.eight_mul_dvd_ramOrder {l : ℕ} (hl : l ∈ B.host.small) : 8 * l ∣ B.ramOrder := by sorry
