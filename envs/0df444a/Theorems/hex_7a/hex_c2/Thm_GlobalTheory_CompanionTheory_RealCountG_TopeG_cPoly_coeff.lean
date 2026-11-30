-- Prove2me | Theorems.hex_7a.hex_c2.Thm_GlobalTheory_CompanionTheory_RealCountG_TopeG_cPoly_coeff
-- name    : GlobalTheory.CompanionTheory.RealCountG.TopeG.cPoly_coeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:26:31.303546+00:00
-- url     : https://prove2.me/theorems/7ac2ab46-b3ad-5295-a71c-0aecfb653657
-- title:
--   Tope G: c Poly coeff
-- statement:
--   The Tope G construction uses the c Poly coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualWeightsDominated.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualWeightsDominated.lean#L17-L23

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_fb.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightSpacesSpanStatement
import Definitions.hex_d8.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorCharInjective
import Definitions.hex_6c.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightPolynomialTraceIdentityStatement
import Definitions.hex_c5.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominanceOfWeylCharacterCoeffStatement
import Definitions.hex_03.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightsDominated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCount.Tope
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.TopeG

theorem GlobalTheory.CompanionTheory.RealCountG.TopeG.cPoly_coeff {n : ℕ} (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (μ : Fin n → ℤ) :
    (cPoly s c).coeff μ = if μ ∈ s then c μ else 0 := by sorry
