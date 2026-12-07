-- Prove2me | Theorems.hex_ba.hex_44.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_Ti_ti_diagonal
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.Ti.ti_diagonal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:09:28.303404+00:00
-- url     : https://prove2.me/theorems/ba44fff8-fb1a-5d98-81c8-e12e5b7d7843
-- title:
--   Ti: ti diagonal
-- statement:
--   The Ti construction uses the ti diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransposeInvProperties.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransposeInvProperties.lean#L23-L27

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_1d.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.Ti

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.Ti.ti_diagonal {n : ℕ} (γ : GL (Fin n) ℚ) :
    ti (AdelicGLn.diagonal ℚ n γ) = AdelicGLn.diagonal ℚ n (ti γ) := by sorry
