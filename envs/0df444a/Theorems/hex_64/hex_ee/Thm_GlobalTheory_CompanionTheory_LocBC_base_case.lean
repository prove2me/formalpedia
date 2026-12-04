-- Prove2me | Theorems.hex_64.hex_ee.Thm_GlobalTheory_CompanionTheory_LocBC_base_case
-- name    : GlobalTheory.CompanionTheory.LocBC.base_case
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:17:52.299838+00:00
-- url     : https://prove2.me/theorems/64ee49a5-55d2-533e-b589-1db62a7c3461
-- title:
--   Loc BC: base case
-- statement:
--   The Loc BC construction uses the base case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ToH0BijectiveOfInitial.lean#L73-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ToH0BijectiveOfInitial.lean#L73-L95

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_0d.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensTransfer
import Definitions.hex_1a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaNat
import Definitions.hex_0a.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClsCongr
import Definitions.hex_52.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SqCSmul
import Definitions.hex_32.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullRestrictFirstPieceCompat
import Definitions.hex_c1.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToH0BijectiveOfInitial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocBC
variable {R R' : Type} [CommRing R] [CommRing R'] {ι : Type} [Fintype ι] [DecidableEq ι] {N : ι → Type}
  [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {Φ : PDF R C} {Φ' : PDF R' C'} {σ : R →+* R'} (m : SMor Φ Φ' σ)

theorem GlobalTheory.CompanionTheory.LocBC.base_case {D : C} {D' : C'} (hD : Limits.IsInitial D) (hD' : Limits.IsInitial D') (e : D ⟶ m.G.obj D')
    (ν : ∀ i, N i → R') (a b : ι → IdF Φ.A) (a' b' : IdF Φ'.A) (ha : ∀ i n, m.LeC (ν i n) (a i) a')
    (hb : ∀ i n, m.LeC (ν i n) (b i) b')
    (h : Tens R (N := N) (M := fun i => (sq (a i) (b i)).obj D) (M' := (sq a' b').obj D')
      fun i n x => (m.sqC (ν i n) (ha i n) (hb i n)).τ D' (((sq (a i) (b i)).map e).hom x)) (j : ℕ) :
    Tens R (N := N) (M := fun i => CH.H (sq (a i) (b i)) j) (M' := CH.H (sq a' b') j)
      fun i n x => (m.sqC (ν i n) (ha i n) (hb i n)).pull j x := by sorry
