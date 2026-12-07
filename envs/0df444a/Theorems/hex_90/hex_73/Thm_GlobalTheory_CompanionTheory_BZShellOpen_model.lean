-- Prove2me | Theorems.hex_90.hex_73.Thm_GlobalTheory_CompanionTheory_BZShellOpen_model
-- name    : GlobalTheory.CompanionTheory.BZShellOpen.model
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:39:58.299598+00:00
-- url     : https://prove2.me/theorems/9073b8ef-e674-5a66-82c2-5073578f606d
-- title:
--   BZShell Open: model
-- statement:
--   The BZShell Open construction uses the model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzFunctionsEmbedCuspidalDerivative.lean#L490-L496
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzFunctionsEmbedCuspidalDerivative.lean#L490-L496

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_2b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueSequenceHolds
import Definitions.hex_d9.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiGpCommutationHolds
import Definitions.hex_15.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgCommutationHoldsStatement
import Definitions.hex_a3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Definitions.hex_10.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetIteratedPhiEquiv
import Definitions.hex_f9.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernel
import Definitions.hex_3c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeZeroWhittakerKernel
import Definitions.hex_88.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistedKernelTopStatement
import Definitions.hex_52.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalIsGenericStatement
import Definitions.hex_db.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivariantFunctionalsEqDualAnnihilator
import Definitions.hex_4e.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipBEqUnipotent
import Definitions.hex_62.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFilterSuperdiag
import Definitions.hex_df.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedEqFixedVectors
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_94.hex_3b.Def_GroundTheory_AutomorphicForms_ContragredientTranspose
import Definitions.hex_41.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionsEmbedCuspidalDerivative
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_53.hex_84.Thm_GlobalTheory_Published_BesselUniquenessReal_model

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShellOpen
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open GlobalTheory.LocGL GlobalTheory.BZSeg
open GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.MirLevi GlobalTheory.CompanionTheory.BZOnto.PerpSmall

theorem GlobalTheory.CompanionTheory.BZShellOpen.model (t : ℕ) (c : 0 + t = t) (τ : MRep k 0) (σ : GRep k t) (hτ : IsSmooth τ.ρ) (hσ : IsSmooth σ.ρ)
    (h1 : Module.finrank ℂ τ.V = 1) :
    ∃ e : SchF k t σ.V ≃ₗ[ℂ] (mcast c (prodPGn τ σ)).V,
      (∀ x f, e (shiftF x f) = (mcast c (prodPGn τ σ)).ρ (uM t x) (e f)) ∧
      ∀ g f, e (actF (σ.tw (-1 / 2)).ρ g f) = (mcast c (prodPGn τ σ)).ρ (levi k t g) (e f) := by sorry
