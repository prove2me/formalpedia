-- Prove2me | Theorems.hex_7a.hex_03.Thm_GlobalTheory_CompanionTheory_CocProd_ga_add
-- name    : GlobalTheory.CompanionTheory.CocProd.ga_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:47:14.361717+00:00
-- url     : https://prove2.me/theorems/7a0351e9-c7b6-5eca-8585-02a17da9c218
-- title:
--   Coc Prod: ga add
-- statement:
--   The Coc Prod construction uses the ga add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DFormMem.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DFormMem.lean#L30-L38

import Mathlib
import Definitions.hex_b9.hex_fd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DpZeroRight
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CocProd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {d : ℕ}
  (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T)

theorem GlobalTheory.CompanionTheory.CocProd.ga_add (i : Fin d) {n : ℕ} (s : ComposableArrows C n) (p q r : Fin (n + 1)) (h : p ≤ q) (h' : q ≤ r) :
    ga E σ i s p r (h.trans h') = ga E σ i s p q h + ga E σ i s q r h' := by sorry
