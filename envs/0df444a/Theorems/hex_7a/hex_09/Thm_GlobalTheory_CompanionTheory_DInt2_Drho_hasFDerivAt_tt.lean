-- Prove2me | Theorems.hex_7a.hex_09.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_hasFDerivAt_tt
-- name    : GlobalTheory.CompanionTheory.DInt2.Drho.hasFDerivAt_tt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:34:48.220801+00:00
-- url     : https://prove2.me/theorems/7a093442-e2b4-578a-8271-a72945c1be22
-- title:
--   Drho: has FDeriv At tt
-- statement:
--   The Drho construction uses the has FDeriv At tt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarizationCoordinateDerivativeBounds.lean#L103-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarizationCoordinateDerivativeBounds.lean#L103-L118

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_e8.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.Drho

theorem GlobalTheory.CompanionTheory.DInt2.Drho.hasFDerivAt_tt (h : M22) (h0 : al h ≠ 0) :
    HasFDerivAt tt
      ((al h ^ 2)⁻¹ • detC h +
        ((((Matrix.of h).det : ℝ) : ℂ) * (-((al h ^ 2) ^ 2)⁻¹)) • (al h • alC + al h • alC)) h := by sorry
