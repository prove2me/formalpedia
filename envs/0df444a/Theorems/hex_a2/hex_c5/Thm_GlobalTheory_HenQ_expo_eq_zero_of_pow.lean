-- Prove2me | Theorems.hex_a2.hex_c5.Thm_GlobalTheory_HenQ_expo_eq_zero_of_pow
-- name    : GlobalTheory.HenQ.expo_eq_zero_of_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:13:26.732896+00:00
-- url     : https://prove2.me/theorems/a2c58071-771a-5597-a42e-c547a6613069
-- title:
--   Hen Q: expo eq zero of pow
-- statement:
--   The Hen Q construction uses the expo eq zero of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpoEqZeroOfPow.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpoEqZeroOfPow.lean#L17-L28

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_8c.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_EigOfSat
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DifferentiableAtChart
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_94.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_LevelS
import Definitions.hex_76.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_DirChar
import Definitions.hex_95.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_CharVal
import Definitions.hex_f6.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedAtValueHeckeCharCompIdeleNorm
import Definitions.hex_c0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpoEqZeroOfPow
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_00.hex_25.Thm_Formalism_L2_SG_Pf_OrderedProducts_expo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix UpperTheory.V
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin pLoc)
open UpperTheory.V.TR (infGL CuspSub)
open GlobalTheory GlobalTheory.HenQ

theorem GlobalTheory.HenQ.expo_eq_zero_of_pow {K : Type} [Field K] [NumberField K] [IsTotallyReal K] (ξ : Formalism.L2.Host.HChar K) {N : ℕ}
    (hN : 0 < N) (h : ξ ^ N = 1) (v : InfinitePlace K) : TR.expo ξ v = 0 := by sorry
