-- Prove2me | Theorems.hex_54.hex_e6.Thm_GlobalTheory_CompanionTheory_ThetaGLLen_coinv_of_subsingleton
-- name    : GlobalTheory.CompanionTheory.ThetaGLLen.coinv_of_subsingleton
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:33:47.097624+00:00
-- url     : https://prove2.me/theorems/54e60dc4-7b87-51e5-839c-24c23810c75e
-- title:
--   Theta GLLen: coinv of subsingleton
-- statement:
--   The Theta GLLen construction uses the coinv of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasFiniteLengthOfSubsingleton.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasFiniteLengthOfSubsingleton.lean#L25-L28

import Mathlib
import Definitions.hex_26.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibRepApply
import Definitions.hex_8a.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsExactStatement
import Definitions.hex_f0.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwistedRankQuotientStatement
import Definitions.hex_fb.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaEquivInducedFibreStatement
import Definitions.hex_25.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantsFiniteOfSmoothLeviStatement
import Definitions.hex_00.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreRepresentationSmoothStatement
import Definitions.hex_3d.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsSwapStatement
import Definitions.hex_6f.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasFiniteLengthOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences GlobalTheory.RankStrataProof GlobalTheory.CompanionTheory.ThetaGLLen Matrix Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaGLLen
variable {Γ G V U : Type} [Group Γ] [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

theorem GlobalTheory.CompanionTheory.ThetaGLLen.coinv_of_subsingleton [Subsingleton V] (τ : Representation ℂ (Γ × G) V) (ψ : Γ →* ℂˣ) :
    HasFiniteLength (coinv τ ψ) := by sorry
