-- Prove2me | Theorems.hex_88.hex_f0.Thm_GlobalTheory_CompanionTheory_MixZ_PolarProof_lin_add
-- name    : GlobalTheory.CompanionTheory.MixZ.PolarProof.lin_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:17:12.88463+00:00
-- url     : https://prove2.me/theorems/88f0e103-eee8-58a6-9d36-7a0d9be255c7
-- title:
--   Polar Proof: lin add
-- statement:
--   The Polar Proof construction uses the lin add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedPolarizationIdentity.lean#L153-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedPolarizationIdentity.lean#L153-L154

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_a0.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedPolarizationIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.ArInt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.PolarProof
variable {κ : Type} [Fintype κ]

theorem GlobalTheory.CompanionTheory.MixZ.PolarProof.lin_add (a b : κ → ℤ) : lin (fun o => ((a + b) o : ℝ)) = lin (fun o => (a o : ℝ)) + lin (fun o => (b o : ℝ)) := by sorry
