-- Prove2me | Theorems.hex_ab.hex_e5.Thm_GlobalTheory_CompanionTheory_RankinSelberg_inv_val
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.inv_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:15.572543+00:00
-- url     : https://prove2.me/theorems/abe50f48-fc4f-5f6d-90cd-952092cb884b
-- title:
--   Rankin Selberg: inv val
-- statement:
--   The Rankin Selberg construction uses the inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegralAbsoluteConvergence.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegralAbsoluteConvergence.lean#L32-L35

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

theorem GlobalTheory.CompanionTheory.RankinSelberg.inv_val (g : G2) : ((g⁻¹ : G2) : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) =
    (((GeneralLinearGroup.det g)⁻¹ : (𝔸[ℚ])ˣ) : 𝔸[ℚ]) • (g : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]).adjugate := by sorry
