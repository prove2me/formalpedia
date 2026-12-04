-- Prove2me | Theorems.hex_a2.hex_91.Thm_GlobalTheory_CompanionTheory_SiegelEscape_exists_eq_of_mem_lat
-- name    : GlobalTheory.CompanionTheory.SiegelEscape.exists_eq_of_mem_lat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:38:09.336225+00:00
-- url     : https://prove2.me/theorems/a29150d2-3761-59be-ad91-8af7294405ee
-- title:
--   Siegel Escape: exists eq of mem lat
-- statement:
--   The Siegel Escape construction uses the exists eq of mem lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleVecMulUnipMatrix.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleVecMulUnipMatrix.lean#L16-L33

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

theorem GlobalTheory.CompanionTheory.SiegelEscape.exists_eq_of_mem_lat {γ : AdelicGLn.AdelicGL K n} (hγ : γ ∈ lat K n) :
    ∃ (γ₀ : GL (Fin n) K) (u : IdeleGroup K),
      γ = AdelicGLn.diagonal K n γ₀ * scalarUnits K n u := by sorry
