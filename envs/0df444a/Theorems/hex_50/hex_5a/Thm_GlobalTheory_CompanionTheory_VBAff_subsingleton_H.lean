-- Prove2me | Theorems.hex_50.hex_5a.Thm_GlobalTheory_CompanionTheory_VBAff_subsingleton_H
-- name    : GlobalTheory.CompanionTheory.VBAff.subsingleton_H
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:56:35.835485+00:00
-- url     : https://prove2.me/theorems/505a8fc4-2714-5af3-a15f-8ddf2b76969a
-- title:
--   VBAff: subsingleton H
-- statement:
--   The VBAff construction uses the subsingleton H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineCoverHigherCohomologyVanishes.lean#L557-L569
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineCoverHigherCohomologyVanishes.lean#L557-L569

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_92.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_AffineVanishing
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_e7.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverHigherCohomologyVanishes
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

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
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.VBAff

theorem GlobalTheory.CompanionTheory.VBAff.subsingleton_H : ∀ {O : Type} [CommRing O] {X : Scheme.{0}} (str : ∀ W : X.Opens, O →+* Γ(X, W)) (W : X.Opens) (hW : IsAffineOpen W)
    {ι : Type} [Fintype ι] (U : ι → X.Opens) (hU : (⨆ α, U α) = W) (ha : ∀ n (i : Fin (n + 1) → ι), IsAffineOpen (capO U i))
    (K : Cos.{1} O) (V : VB str U K) (p : ℕ), Subsingleton (K.cx.H (p + 1)) := by sorry
