-- Prove2me | Theorems.hex_8e.hex_cb.Thm_GlobalTheory_CompanionTheory_RgGu_PsiGP_coinv_intertwine
-- name    : GlobalTheory.CompanionTheory.RgGu.PsiGP.coinv_intertwine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:25:18.276203+00:00
-- url     : https://prove2.me/theorems/8ecb50cd-8938-54b6-8c42-2628172b7f14
-- title:
--   Psi GP: coinv intertwine
-- statement:
--   The Psi GP construction uses the coinv intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PsiGpCommutationHolds.lean#L83-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PsiGpCommutationHolds.lean#L83-L94

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoFunSmooth
import Definitions.hex_94.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirProjEqOneOfMem
import Definitions.hex_70.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinus
import Definitions.hex_e1.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingMirabolicVanishing
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuousStatement
import Definitions.hex_68.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HGPClosedStatement
import Definitions.hex_07.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHGPIffParabolicStatement
import Definitions.hex_a0.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjLeviFormulaStatement
import Definitions.hex_02.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjUnipotentStatement
import Definitions.hex_a7.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjUnipotentSurjectiveStatement
import Definitions.hex_9e.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionTwistedKernelStatement
import Definitions.hex_1a.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PsiGpCommutationHolds
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgGu GlobalTheory.CompanionTheory.RgGu.PsiGP
variable {G M W W' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group M]
  [TopologicalSpace M] [IsTopologicalGroup M] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

theorem GlobalTheory.CompanionTheory.RgGu.PsiGP.coinv_intertwine (H U : Subgroup G) (Q : Subgroup M) (s : M →* G) (χ : M →* ℂˣ)
    (σ : Representation ℂ H W) (σ' : Representation ℂ Q W') (c : W →ₗ[ℂ] W')
    (E : (cIndSpace H σ ⧸ twKer (cInd H σ) U 1) ≃ₗ[ℂ] smoothPart (ind Q σ'))
    (hE : ∀ (f : cIndSpace H σ) (x : M), (E (Submodule.Quotient.mk f)).1.1 x = (χ x : ℂ) • c (f.1.1.1 (s x)))
    (g : M) (f : cIndSpace H σ) :
    E ((χ g : ℂ) • Submodule.Quotient.mk (cInd H σ (s g) f)) = smInd Q σ' g (E (Submodule.Quotient.mk f)) := by sorry
