-- Prove2me | Theorems.hex_8e.hex_bb.Thm_GlobalTheory_Mean4_antisym_of_eventually
-- name    : GlobalTheory.Mean4.antisym_of_eventually
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:51:32.303627+00:00
-- url     : https://prove2.me/theorems/8ebb8b10-e178-50ff-a546-14672dfef17a
-- title:
--   Mean4: antisym of eventually
-- statement:
--   The Mean4 construction uses the antisym of eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntisymOfEventually.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntisymOfEventually.lean#L11-L22

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_85.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymOfEventually
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.antisym_of_eventually :
    ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (Φ : ℝ → Fn Y) (hh : Fn Y), LimFam Φ → (∀ B : ℝ, 2 ≤ B → ∀ᶠ R in atTop, ∀ (τ : D.what₂.Tau) (a b : Fin Y.N), (b : ℕ) = a + 1 → (b : ℕ) ≠ Y.j → ∀ u : Wt Y, Y.arDeg (setB Y B) R (linRoot u ^ (dimFl D.what₂.Tau Y.N + 1)) + Y.arDeg (setB Y B) R (linRoot (fun σ i => u (swapAt τ a b (σ, i)).1 (swapAt τ a b (σ, i)).2) ^ (dimFl D.what₂.Tau Y.N + 1)) = Y.vol * (atWt Y hh u + atWt Y hh (fun σ i => u (swapAt τ a b (σ, i)).1 (swapAt τ a b (σ, i)).2))) → Antisym Φ hh := by sorry
