-- Prove2me | Theorems.hex_49.hex_d4.Thm_GlobalTheory_CompanionTheory_RankinSelberg_det_inverse_twist_weyl_transpose
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.det_inverse_twist_weyl_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:08.85053+00:00
-- url     : https://prove2.me/theorems/49d446fe-98b0-5e18-b703-3320d146122c
-- title:
--   Rankin Selberg: det inverse twist weyl transpose
-- statement:
--   The Rankin Selberg construction uses the det inverse twist weyl transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegralAbsoluteConvergence.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegralAbsoluteConvergence.lean#L37-L47

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b0.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegralAbsoluteConvergence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.Automorphic
open GroundTheory.Automorphic.Adele2
open Ad3 Ad3.R
open scoped NumberField.AdeleRing
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg

theorem GlobalTheory.CompanionTheory.RankinSelberg.det_inverse_twist_weyl_transpose (g : G2) :
    ((inv2 g : G2) : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) *
        (((w0 : G2)⁻¹ : G2) : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) =
      (((w0 : G2)⁻¹ : G2) : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) *
        ((g⁻¹ : G2) : Matrix (Fin 2) (Fin 2) 𝔸[ℚ])ᵀ := by sorry
