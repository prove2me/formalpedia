-- Prove2me | Theorems.hex_86.hex_11.Thm_GlobalTheory_CompanionTheory_KunAffP_tensor_etale
-- name    : GlobalTheory.CompanionTheory.KunAffP.tensor_etale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:01:17.591035+00:00
-- url     : https://prove2.me/theorems/8611916d-6aa1-5c66-b019-fa051a67175c
-- title:
--   Kun Aff P: tensor etale
-- statement:
--   The Kun Aff P construction uses the tensor etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleMapRight.lean#L141-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleMapRight.lean#L141-L155

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleMapRight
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunAffP
universe u₁ u₂ u₃ u₄ u₅
variable {K : Type} [CommRing K]

theorem GlobalTheory.CompanionTheory.KunAffP.tensor_etale {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
    (ψ : TensorProduct K A B ≃ₐ[K] C) {d d' : ℕ} (x : Fin d → A) (y : Fin d' → B)
    (hx : (MvPolynomial.eval₂Hom (algebraMap K A) x : MvPolynomial (Fin d) K →+* A).Etale)
    (hy : (MvPolynomial.eval₂Hom (algebraMap K B) y : MvPolynomial (Fin d') K →+* B).Etale) :
    (MvPolynomial.eval₂Hom (algebraMap K C) (Fin.append (fun i => ψ (x i ⊗ₜ 1)) (fun i => ψ (1 ⊗ₜ y i))) :
      MvPolynomial (Fin (d + d')) K →+* C).Etale := by sorry
