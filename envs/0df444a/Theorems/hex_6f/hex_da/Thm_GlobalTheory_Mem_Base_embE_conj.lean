-- Prove2me | Theorems.hex_6f.hex_da.Thm_GlobalTheory_Mem_Base_embE_conj
-- name    : GlobalTheory.Mem.Base.embE_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:14:36.701373+00:00
-- url     : https://prove2.me/theorems/6fda323f-c9d7-5683-9a8d-397b62fd7dbd
-- title:
--   Base: emb E conj
-- statement:
--   The Base construction uses the emb E conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/RootOfUnityEightQMemCoeffGaloisSubfield.lean#L335-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/RootOfUnityEightQMemCoeffGaloisSubfield.lean#L335-L340

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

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
attribute [instance] Base.instLL Base.nfLL Base.starLL Base.galLL
open GlobalTheory.Mem.Base
variable (B : Base)

theorem GlobalTheory.Mem.Base.embE_conj (x : B.host.E) : B.embE (B.host.conj x) = star (B.embE x) := by sorry
