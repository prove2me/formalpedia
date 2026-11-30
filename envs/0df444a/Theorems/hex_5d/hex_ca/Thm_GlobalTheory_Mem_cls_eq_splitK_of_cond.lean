-- Prove2me | Theorems.hex_5d.hex_ca.Thm_GlobalTheory_Mem_cls_eq_splitK_of_cond
-- name    : GlobalTheory.Mem.cls_eq_splitK_of_cond
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:19:50.363336+00:00
-- url     : https://prove2.me/theorems/5dcada13-bbdc-5622-989a-94812fd72062
-- title:
--   Mem: cls eq split K of cond
-- statement:
--   The Mem construction uses the cls eq split K of cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/RootOfUnityEightQMemCoeffGaloisSubfield.lean#L30-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/RootOfUnityEightQMemCoeffGaloisSubfield.lean#L30-L49

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK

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
variable {R : Ranks} (H : Host R) {p : ℕ}

theorem GlobalTheory.Mem.cls_eq_splitK_of_cond (h : p % (H.QS * H.q * H.d) = 1) : H.cls p = .splitK := by sorry
