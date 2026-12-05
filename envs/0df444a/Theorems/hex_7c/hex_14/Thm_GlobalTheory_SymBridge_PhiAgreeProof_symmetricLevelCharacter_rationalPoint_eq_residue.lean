-- Prove2me | Theorems.hex_7c.hex_14.Thm_GlobalTheory_SymBridge_PhiAgreeProof_symmetricLevelCharacter_rationalPoint_eq_residue
-- name    : GlobalTheory.SymBridge.PhiAgreeProof.symmetricLevelCharacter_rationalPoint_eq_residue
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:21:11.777234+00:00
-- url     : https://prove2.me/theorems/7c14b068-4eac-5527-8aa3-3b6eca2f1821
-- title:
--   Phi Agree Proof: symmetric Level Character rational Point eq residue
-- statement:
--   The Phi Agree Proof construction uses the symmetric Level Character rational Point eq residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymLevelTestFunctionsAgreeRationalPoints.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymLevelTestFunctionsAgreeRationalPoints.lean#L24-L24

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_a2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionChainLatticeEntriesAgreeStatement
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_23.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainPatternIteratedStatement
import Definitions.hex_f9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedDepthOneLevelCharacterClosedFormStatement
import Definitions.hex_c2.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedLevelPatternToFramePlacesStatement
import Definitions.hex_8a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedLevelPatternOfFramePlacesStatement
import Definitions.hex_9a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelCharacterByResidueCharacterStatement
import Definitions.hex_84.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelTestFunctionsAgreeRationalPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.SymBridge GlobalTheory.SymBridge.PhiAgreeProof

theorem GlobalTheory.SymBridge.PhiAgreeProof.symmetricLevelCharacter_rationalPoint_eq_residue : ∀ (E K k : Type) [Field E] [NumberField E] [StarRing E] [Field K] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (ι : E →+* k) (σ₀ : K →+* ℂ) (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (s κ : ℕ) (S : SymData k s κ), Comparison₂ P q ι σ₀ ψ₀ χ S → ∀ (M : ℕ → ℕ → E), (∀ p p', p < κ + s + 1 → p' < κ + s + 1 → IntAt P (M p p')) → ∀ (g : S.P.J), (g : GL (Fin κ ⊕ Fin (s + 1)) k).val = Matrix.of (fun a b => ι (M (GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.framePos κ (s + 1) a) (GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.framePos κ (s + 1) b))) → ((S.P.lam g : ℂˣ) : ℂ) = σ₀ (ψ₀ (redP P (∑ i ∈ Finset.range (κ - 1), M i (i + 1) + ∑ i ∈ Finset.range (κ + s + 1 - κ - 1), M (κ + i) (κ + i + 1)))) := by sorry
