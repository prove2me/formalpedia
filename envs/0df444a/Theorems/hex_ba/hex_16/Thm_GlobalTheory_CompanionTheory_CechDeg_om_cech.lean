-- Prove2me | Theorems.hex_ba.hex_16.Thm_GlobalTheory_CompanionTheory_CechDeg_om_cech
-- name    : GlobalTheory.CompanionTheory.CechDeg.om_cech
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:30:21.362694+00:00
-- url     : https://prove2.me/theorems/ba165942-b953-5139-bf9a-91a80d9a0cd0
-- title:
--   Cech Deg: om cech
-- statement:
--   The Cech Deg construction uses the om cech property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CovGlue.lean#L403-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CovGlue.lean#L403-L428

import Mathlib
import Definitions.hex_28.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_IsFormT
import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_6d.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_TopRes
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_dd.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_CechAugRowU
import Definitions.hex_25.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CocycleZero
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_28.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenFiniteInfIff
import Definitions.hex_f5.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovGlue
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh
noncomputable section

theorem GlobalTheory.CompanionTheory.CechDeg.om_cech : ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) {ι : Type} (U : ι → X.Opens),
    (⨆ α, U α) = ⊤ → ∀ a : ℕ, (∀ S : Finset ι, S.Nonempty → ∀ j < a, Subsingleton (CrystallineSemistableComparison.Onto.HV q (⨅ α ∈ S, U α) a j)) →
    ∀ (h : ∀ α, CrystallineSemistableComparison.Onto.inU q (U α) ≤ CrystallineSemistableComparison.Onto.inU q ⊤)
      (h₁ : ∀ α β, CrystallineSemistableComparison.Onto.inU q (U α ⊓ U β) ≤ CrystallineSemistableComparison.Onto.inU q (U α))
      (h₂ : ∀ α β, CrystallineSemistableComparison.Onto.inU q (U α ⊓ U β) ≤ CrystallineSemistableComparison.Onto.inU q (U β)),
    Function.Injective (fun (x : CrystallineSemistableComparison.Onto.HV q ⊤ a a) α => (CrystallineSemistableComparison.Pb.resU (CrystallineSemistableComparison.Onto.G q a) (h α)).pull a x) ∧
    ∀ y : ∀ α, CrystallineSemistableComparison.Onto.HV q (U α) a a,
      (∀ α β, (CrystallineSemistableComparison.Pb.resU (CrystallineSemistableComparison.Onto.G q a) (h₁ α β)).pull a (y α) = (CrystallineSemistableComparison.Pb.resU (CrystallineSemistableComparison.Onto.G q a) (h₂ α β)).pull a (y β)) →
      ∃ x, ∀ α, (CrystallineSemistableComparison.Pb.resU (CrystallineSemistableComparison.Onto.G q a) (h α)).pull a x = y α := by sorry
