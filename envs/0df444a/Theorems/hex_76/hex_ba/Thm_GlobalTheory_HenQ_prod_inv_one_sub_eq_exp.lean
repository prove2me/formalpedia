-- Prove2me | Theorems.hex_76.hex_ba.Thm_GlobalTheory_HenQ_prod_inv_one_sub_eq_exp
-- name    : GlobalTheory.HenQ.prod_inv_one_sub_eq_exp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:28:52.585125+00:00
-- url     : https://prove2.me/theorems/76ba3834-a320-561a-aa8c-28aab248b103
-- title:
--   Hen Q: prod inv one sub eq exp
-- statement:
--   The Hen Q construction uses the prod inv one sub eq exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerLLocPolyNeZeroFarRight.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerLLocPolyNeZeroFarRight.lean#L13-L28

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableAbsNormRpowHeightOneSpectrum
import Definitions.hex_4a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EulerLLocPolyNeZeroFarRight
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Polynomial GroundTheory.Automorphic UpperTheory.V
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin)
open UpperTheory.V.TR (Rinf Lie chart infGL pInf toL rmul invSet CuspSub)
open scoped ContDiff
open GlobalTheory.HenQ
open GlobalTheory GlobalTheory.HenQ

theorem GlobalTheory.HenQ.prod_inv_one_sub_eq_exp (x : ℂ) (m : Multiset ℂ) (h : ∀ b ∈ m, ‖b * x‖ ≤ 1 / 2) :
    (m.map fun b => (1 - b * x)⁻¹).prod =
      Complex.exp ((m.map fun b => -Complex.log (1 - b * x)).sum) := by sorry
