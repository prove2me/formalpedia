-- Prove2me | Theorems.hex_ad.hex_06.Thm_GlobalTheory_CompanionTheory_ConvMat_stab_unip
-- name    : GlobalTheory.CompanionTheory.ConvMat.stab_unip
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:53.641294+00:00
-- url     : https://prove2.me/theorems/ad06170b-1571-5137-bcc4-b5beabc6cb67
-- title:
--   Conv Mat: stab unip
-- statement:
--   The Conv Mat construction uses the stab unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermConvolutionHecke.lean#L160-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermConvolutionHecke.lean#L160-L174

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
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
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
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n a b : ℕ}

theorem GlobalTheory.CompanionTheory.ConvMat.stab_unip (h : a + b = n) (w : Pl E) (K' : Subgroup (GLw n w))
    (hN : ∀ k ∈ GlobalTheory.LFun.KGL w n, ∀ k' ∈ K', k * k' * k⁻¹ ∈ K') (f : GLw n w → ℂ)
    (hr : ∀ u ∈ K', ∀ g, f (g * u) = f g) (c d : GLw n w) (hd : d ∈ GlobalTheory.LFun.KGL w n)
    (m : GLw a w × GLw b w) :
    uLev h w K' ≤ rStab (fun Y : NM a b w => f (c * blk h w m (Multiplicative.toAdd Y) * d)) := by sorry
