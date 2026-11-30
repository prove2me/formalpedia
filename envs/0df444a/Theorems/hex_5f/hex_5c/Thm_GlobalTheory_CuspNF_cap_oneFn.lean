-- Prove2me | Theorems.hex_5f.hex_5c.Thm_GlobalTheory_CuspNF_cap_oneFn
-- name    : GlobalTheory.CuspNF.cap_oneFn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:59:10.725513+00:00
-- url     : https://prove2.me/theorems/5f5c124c-eec1-449e-ad51-17f0987a2efd
-- title:
--   Cusp NF: cap one Fn
-- statement:
--   The Cusp NF construction uses the cap one Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/DifferentiableAtChart.lean#L638-L641
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/DifferentiableAtChart.lean#L638-L641

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DifferentiableAtChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.LFun GlobalTheory.CuspRep
open scoped ContDiff Classical
open GlobalTheory GlobalTheory.CuspNF
variable (E : Type) [Field E] [NumberField E]
variable {E} {a : ℕ}

theorem GlobalTheory.CuspNF.cap_oneFn (τ : E →+* ℂ) (u : ℂ) :
    cap τ u (oneFn E a) = (∏ k : Fin a, (u + (((a : ℂ) - 1) / 2 - (k : ℕ)))) • oneFn E a := by sorry
