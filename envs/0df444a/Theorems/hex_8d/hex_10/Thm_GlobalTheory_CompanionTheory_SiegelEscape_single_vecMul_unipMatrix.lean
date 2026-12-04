-- Prove2me | Theorems.hex_8d.hex_10.Thm_GlobalTheory_CompanionTheory_SiegelEscape_single_vecMul_unipMatrix
-- name    : GlobalTheory.CompanionTheory.SiegelEscape.single_vecMul_unipMatrix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:38:26.059756+00:00
-- url     : https://prove2.me/theorems/8d103893-a615-5089-b927-4fd65d133747
-- title:
--   Siegel Escape: single vec Mul unip Matrix
-- statement:
--   The Siegel Escape construction uses the single vec Mul unip Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleVecMulUnipMatrix.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleVecMulUnipMatrix.lean#L66-L71

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_f0.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleVecMulUnipMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology Matrix
open scoped NumberField.AdeleRing
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
  GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Rs.An
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelEscape
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SiegelEscape.single_vecMul_unipMatrix {r : ℕ} {l : Fin n} (hl : r ≤ (l : ℕ)) (X : UPos n r → 𝔸[K]) :
    Pi.single l (1 : 𝔸[K]) ᵥ* unipMatrix X = Pi.single l (1 : 𝔸[K]) := by sorry
