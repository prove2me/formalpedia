-- Prove2me | Theorems.hex_83.hex_63.Thm_GlobalTheory_CMSpan_functional_single
-- name    : GlobalTheory.CMSpan.functional_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:06:11.82086+00:00
-- url     : https://prove2.me/theorems/836336cb-9720-5959-853b-15f9ff4cdd3e
-- title:
--   CMSpan: functional single
-- statement:
--   The CMSpan construction uses the functional single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLatticeImageSpansReal.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLatticeImageSpansReal.lean#L11-L23

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_ae.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeImageSpansReal
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
open GlobalTheory GlobalTheory.CMSpan
open ComplexConjugate

theorem GlobalTheory.CMSpan.functional_single {n : ℕ} (f : (Fin n → ℂ) →ₗ[ℝ] ℝ) (j : Fin n) (z : ℂ) :
    ((f (Pi.single j z) : ℝ) : ℂ) =
      (((f (Pi.single j 1) : ℂ) - Complex.I * (f (Pi.single j Complex.I) : ℂ)) / 2) * z +
      conj (((f (Pi.single j 1) : ℂ) - Complex.I * (f (Pi.single j Complex.I) : ℂ)) / 2) * conj z := by sorry
