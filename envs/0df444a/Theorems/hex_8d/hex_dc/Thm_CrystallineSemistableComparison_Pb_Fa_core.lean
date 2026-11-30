-- Prove2me | Theorems.hex_8d.hex_dc.Thm_CrystallineSemistableComparison_Pb_Fa_core
-- name    : CrystallineSemistableComparison.Pb.Fa.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:57:06.183622+00:00
-- url     : https://prove2.me/theorems/8ddcf29e-005b-51f3-84d6-be23f7f48ce5
-- title:
--   Fa: core
-- statement:
--   The Fa construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusFactorisation/ExistsAlpha.lean#L51-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusFactorisation/ExistsAlpha.lean#L51-L75

import Mathlib
import Definitions.hex_14.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_TwistedRepresentations_Tens
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_bb.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeLimitSystemStatement
import Definitions.hex_b0.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_ExistsAlpha
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Fa
variable {W A : Type} [CommRing W] [CommRing A] [Algebra W A]

theorem CrystallineSemistableComparison.Pb.Fa.core [IsDomain W] [IsDiscreteValuationRing W] (l : ℕ) (hl : Irreducible (l : W)) (S : Sys.{1} W) (c : ℕ) (h1 : Module.Finite W S.lim)
    (h2 : ∀ n (x : S.M n), ((l : W) ^ n) • x = 0) (h3 : ∀ n (x : S.lim), x.1 n = 0 → ∃ y : S.lim, x = ((l : W) ^ n) • y)
    (h4 : ∀ n (x : S.M n), ∃ y : S.lim, y.1 n = ((l : W) ^ c) • x) [Module.Flat W A] [IsAdicComplete (Ideal.span {(l : A)}) A]
    (T : Sys.{1} A) (g : ∀ n, S.M n →+ T.M n) (hg : ∀ n (w : W) y, g n (w • y) = algebraMap W A w • g n y)
    (hr : ∀ n y, T.r n (g (n + 1) y) = g n (S.r n y))
    (hb : ∀ n, Tens W (N := fun _ : Unit => A) (M := fun _ => S.M n) (M' := T.M n) fun _ a y => a • g n y)
    (g' : ∀ n, S.lim →+ T.M n) (hg' : ∀ n (w : W) y, g' n (w • y) = algebraMap W A w • g' n y) (e : ∀ n y, g' n y = g n (y.1 n)) :
    (∀ w, (∀ n, ev (g' n) (hg' n) w = 0) → w = 0) ∧
      ∀ z : ∀ n, T.M n, (∀ n, T.r n (z (n + 1)) = z n) → ∃ w, ∀ n, ev (g' n) (hg' n) w = (l ^ c) • z n := by sorry
