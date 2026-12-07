-- Prove2me | Theorems.hex_68.hex_31.Thm_GlobalTheory_CompanionTheory_SplitSwap_hecke_tensor
-- name    : GlobalTheory.CompanionTheory.SplitSwap.hecke_tensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:25:59.112836+00:00
-- url     : https://prove2.me/theorems/6831e146-49ab-58a9-ba1e-a2d96a7390aa
-- title:
--   Split Swap: hecke tensor
-- statement:
--   The Split Swap construction uses the hecke tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedOrbitalSwapConvolution.lean#L93-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedOrbitalSwapConvolution.lean#L93-L102

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_94.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralEqSumSmallerLevelStatement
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
import Definitions.hex_bd.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedOrbitalSwapConvolution
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitSwap
open scoped Pointwise
variable {H : Type} [Group H]
local notation "dg" => (MonoidHom.prod (MonoidHom.id H) (MonoidHom.id H))
local notation "sw" => (MulEquiv.toMonoidHom (MulEquiv.prodComm : H × H ≃* H × H))
variable [TopologicalSpace H]

theorem GlobalTheory.CompanionTheory.SplitSwap.hecke_tensor (L : Subgroup H) [T2Space H] (f₁ f₂ : H → ℂ) (h₁ : IsHecke L f₁) (h₂ : IsHecke L f₂)
    (f : H × H → ℂ) (hf : ∀ y, f y = f₁ y.1 * f₂ y.2) : IsHecke (L.prod L) f := by sorry
