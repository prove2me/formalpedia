-- Prove2me | Theorems.hex_bd.hex_5d.Thm_GlobalTheory_CompanionTheory_PerfectRing_pf_tensor
-- name    : GlobalTheory.CompanionTheory.PerfectRing.pf_tensor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:51:48.013141+00:00
-- url     : https://prove2.me/theorems/bd5d8c54-dbc0-4ec4-b886-c87aa5c8b391
-- title:
--   Perfect Ring: pf tensor
-- statement:
--   The Perfect Ring construction uses the pf tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PerfectTensorProduct.lean#L29-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PerfectTensorProduct.lean#L29-L77

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_ec.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRingHomPowPrimePow
import Definitions.hex_0f.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PfFacts
import Definitions.hex_68.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectTensorProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfectRing

theorem GlobalTheory.CompanionTheory.PerfectRing.pf_tensor : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] (B : Type) [CommRing B]
    [Algebra A B] (K : Type) [CommRing K] [Algebra A K], Pf p A → Pf p B → Pf p K →
    Pf p (B ⊗[A] K) := by sorry
