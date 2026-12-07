-- Prove2me | Theorems.hex_b5.hex_e8.Thm_GlobalTheory_CompanionTheory_ConvMat_hint_swap
-- name    : GlobalTheory.CompanionTheory.ConvMat.hint_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:12:12.065029+00:00
-- url     : https://prove2.me/theorems/b5e822e6-035a-5219-9a20-692197047140
-- title:
--   Conv Mat: hint swap
-- statement:
--   The Conv Mat construction uses the hint swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermConvolutionHecke.lean#L38-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermConvolutionHecke.lean#L38-L78

import Mathlib
import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_1f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetSumCompact
import Definitions.hex_d3.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLocallyConstant
import Definitions.hex_b5.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMulSum
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_03.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexNeZeroOfIsOpen
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_7d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralLeviConstantTerm
import Definitions.hex_9b.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermConvolutionHecke
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConvMat

theorem GlobalTheory.CompanionTheory.ConvMat.hint_swap {H₁ H₂ : Type} [Group H₁] [Group H₂] (A₁ L₁ : Subgroup H₁) (A₂ L₂ : Subgroup H₂)
    (h₁ : L₁ ≤ A₁) (h₂ : L₂ ≤ A₂) (f₁ : L₁.relIndex A₁ ≠ 0) (f₂ : L₂.relIndex A₂ ≠ 0) (u : H₁ → H₂ → ℂ)
    (s₁ : ∀ y, L₁ ≤ rStab (fun x => u x y)) (s₂ : ∀ x, L₂ ≤ rStab (u x))
    (T₁ : Finset (H₁ ⧸ L₁)) (T₂ : Finset (H₂ ⧸ L₂))
    (hT : ∀ x y, u x y ≠ 0 → (x : H₁ ⧸ L₁) ∈ T₁ ∧ (y : H₂ ⧸ L₂) ∈ T₂) :
    hint A₁ (fun x => hint A₂ (u x)) = hint A₂ (fun y => hint A₁ (fun x => u x y)) := by sorry
