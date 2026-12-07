-- Prove2me | Theorems.hex_cc.hex_63.Thm_GlobalTheory_CompanionTheory_ConvMat_hint_conv
-- name    : GlobalTheory.CompanionTheory.ConvMat.hint_conv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:10:45.122391+00:00
-- url     : https://prove2.me/theorems/cc633e91-577a-577f-a3cf-747651855aed
-- title:
--   Conv Mat: hint conv
-- statement:
--   The Conv Mat construction uses the hint conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermConvolutionHecke.lean#L80-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermConvolutionHecke.lean#L80-L106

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
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq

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

theorem GlobalTheory.CompanionTheory.ConvMat.hint_conv {H : Type} [CommGroup H] (A L L' : Subgroup H) (hL : L ≤ A) (hL' : L' ≤ A)
    (f : L.relIndex A ≠ 0) (f' : L'.relIndex A ≠ 0) (p q : H → ℂ) (σ : H →* H)
    (sp : L' ≤ rStab p) (sq : L ≤ rStab q) (hσ : ∀ l ∈ L', σ l ∈ L)
    (T : Finset (H ⧸ L)) (T' : Finset (H ⧸ L'))
    (hT : ∀ Y Y', p Y' ≠ 0 → q (Y * (σ Y')⁻¹) ≠ 0 → (Y : H ⧸ L) ∈ T ∧ (Y' : H ⧸ L') ∈ T') :
    hint A (fun Y => hint A (fun Y' => p Y' * q (Y * (σ Y')⁻¹))) = hint A p * hint A q := by sorry
