-- Prove2me | Theorems.hex_c2.hex_70.Thm_GlobalTheory_CompanionTheory_ConeDerivs_exists_dual_derivations
-- name    : GlobalTheory.CompanionTheory.ConeDerivs.exists_dual_derivations
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:13:32.479457+00:00
-- url     : https://prove2.me/theorems/c270fad3-fe3c-5a30-af64-e53270af5ff8
-- title:
--   Cone Derivs: exists dual derivations
-- statement:
--   The Cone Derivs construction uses the exists dual derivations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDualDerivationsOfCoords.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDualDerivationsOfCoords.lean#L11-L30

import Mathlib
import Definitions.hex_d4.hex_86.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SEqOne
import Definitions.hex_3d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ChainRuleAndJacobianCriterion
import Definitions.hex_9d.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDualDerivationsOfCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeDerivs

theorem GlobalTheory.CompanionTheory.ConeDerivs.exists_dual_derivations : ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    (V : X.Opens) (d : ℕ) (c : Coord q V d), letI := (strV q V).toAlgebra;
    ∃ D : Fin d → Derivation K Γ(X, V) Γ(X, V), ∀ k j, D k (c.t j) = if k = j then 1 else 0 := by sorry
