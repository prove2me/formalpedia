-- Prove2me | Theorems.hex_b4.hex_2a.Thm_PositivityTheory_SiegelWeilFormula_KWhit_Ht_bottom_onto
-- name    : PositivityTheory.SiegelWeilFormula.KWhit.Ht.bottom_onto
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:56:45.217481+00:00
-- url     : https://prove2.me/theorems/b42a319f-b516-57f8-b610-de5138a32bd8
-- title:
--   Ht: bottom onto
-- statement:
--   The Ht construction uses the bottom onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/InFrameForm.lean#L191-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/InFrameForm.lean#L191-L205

import Definitions.hex_92.hex_94.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_IsPureTIff
import Definitions.hex_d6.hex_d4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_ParabolicLowerBlockZero
import Definitions.hex_d1.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_InFrameForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit PositivityTheory.SiegelWeilFormula.KWhit.Ht
open PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
local notation:70 X:70 " ⬝ " Y:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid X Y

theorem PositivityTheory.SiegelWeilFormula.KWhit.Ht.bottom_onto {S : Type} [CommRing S] (O : Subring S) {n : Type} [Fintype n] [DecidableEq n]
    (k k' : Matrix (n ⊕ n) (n ⊕ n) S) (hkk : k * k' = 1) (hk : ∀ i j, k i j ∈ O) (hk' : ∀ i j, k' i j ∈ O) (y : n → S)
    (hy : ∀ i, y i ∈ O) : ∃ y₁ y₂ : n → S, (∀ i, y₁ i ∈ O) ∧ (∀ i, y₂ i ∈ O) ∧
      k.toBlocks₂₁.mulVec y₁ + k.toBlocks₂₂.mulVec y₂ = y := by sorry
