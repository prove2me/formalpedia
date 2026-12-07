-- Prove2me | Theorems.hex_82.hex_bc.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_norm_al_rpol_rpol_le
-- name    : GlobalTheory.CompanionTheory.DInt2.Drho.norm_al_rpol_rpol_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:18.140617+00:00
-- url     : https://prove2.me/theorems/82bc8574-de8b-5dd6-8d98-7c75d47c1d40
-- title:
--   Drho: norm al rpol rpol le
-- statement:
--   The Drho construction uses the norm al rpol rpol le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarizationCoordinateDerivativeBounds.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarizationCoordinateDerivativeBounds.lean#L47-L56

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

theorem GlobalTheory.CompanionTheory.DInt2.Drho.norm_al_rpol_rpol_le (a b c d : Fin 2) (h : M22) :
    ‖al (rpol c d (rpol a b h))‖ ≤ ‖al h‖ := by sorry
