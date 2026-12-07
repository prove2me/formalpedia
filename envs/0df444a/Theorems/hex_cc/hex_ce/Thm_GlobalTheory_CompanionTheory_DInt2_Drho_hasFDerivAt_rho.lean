-- Prove2me | Theorems.hex_cc.hex_ce.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_hasFDerivAt_rho
-- name    : GlobalTheory.CompanionTheory.DInt2.Drho.hasFDerivAt_rho
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:34:54.757757+00:00
-- url     : https://prove2.me/theorems/ccceb6b3-3780-58c4-87e4-9d596c760158
-- title:
--   Drho: has FDeriv At rho
-- statement:
--   The Drho construction uses the has FDeriv At rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarizationCoordinateDerivativeBounds.lean#L72-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarizationCoordinateDerivativeBounds.lean#L72-L81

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

theorem GlobalTheory.CompanionTheory.DInt2.Drho.hasFDerivAt_rho (c d : Fin 2) (h : M22) (h0 : al h ≠ 0) :
    HasFDerivAt (rho c d)
      ((al h)⁻¹ • rC c d + (al (rpol c d h) * (-(al h ^ 2)⁻¹)) • alC) h := by sorry
