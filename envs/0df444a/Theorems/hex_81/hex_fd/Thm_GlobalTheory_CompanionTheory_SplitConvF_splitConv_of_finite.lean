-- Prove2me | Theorems.hex_81.hex_fd.Thm_GlobalTheory_CompanionTheory_SplitConvF_splitConv_of_finite
-- name    : GlobalTheory.CompanionTheory.SplitConvF.splitConv_of_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:43:37.499015+00:00
-- url     : https://prove2.me/theorems/81fd3fc9-2a9b-50c8-8792-ba8d2de92d18
-- title:
--   Split Conv F: split Conv of finite
-- statement:
--   The Split Conv F construction uses the split Conv of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedOrbitalPairConvolution.lean#L42-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedOrbitalPairConvolution.lean#L42-L95

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_75.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralEqSumSmallerLevel
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PLocPrjGOfNotMem
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_76.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSupportFacts
import Definitions.hex_1e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeIntegralFiniteSumStatement
import Definitions.hex_ea.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosetsStatement
import Definitions.hex_45.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactPartDiagonalMapStatement
import Definitions.hex_13.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactConjugacyTransversalStatement
import Definitions.hex_a8.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeConvolutionSupportStatement
import Definitions.hex_74.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexNeZeroOfOpenLeStatement
import Definitions.hex_86.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistedCentralizerDiagonalStatement
import Definitions.hex_69.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedOrbitalSwapConvolutionStatement
import Definitions.hex_ab.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightStabilizerConjBiinvariantFiniteIndexStatement
import Definitions.hex_da.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabilizerIndexNeZero
import Definitions.hex_fb.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedOrbitalPairConvolution
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitConvF

theorem GlobalTheory.CompanionTheory.SplitConvF.splitConv_of_finite : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (σ : H →* H) (K : Subgroup H),
  Continuous σ → (∀ g, σ (σ g) = g) → (∀ k ∈ K, σ k ∈ K) → IsOpen (K : Set H) → IsCompact (K : Set H) → ∀ (d d' : H) (f₁ f₂ : H → ℂ) (K' : Subgroup H),
  IsOpen (K' : Set H) → K' ≤ K → (∀ k ∈ K', σ k ∈ K') → IsHecke K' f₁ → IsHecke K' f₂ →
  Good (MonoidHom.id H) K (d * σ d') →
  (∀ C : Set H, IsCompact C → {q : DoubleCoset.Quotient (twCent (MonoidHom.id H) (d * σ d') : Set H) (K : Set H) |
    ∃ k ∈ K, (Quotient.out q * k)⁻¹ * (d * σ d') * MonoidHom.id H (Quotient.out q * k) ∈ C}.Finite) →
  twOrb ((MonoidHom.prodMap σ σ).comp (MulEquiv.prodComm : H × H ≃* H × H).toMonoidHom) (K.prod K) (d, d') (fun y => f₁ y.1 * f₂ (σ y.2)) =
    twOrb (MonoidHom.id H) K (d * σ d') (fun y => hint K fun z => f₁ z * f₂ (z⁻¹ * y)) := by sorry
