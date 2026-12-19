-- Prove2me | Theorems.hex_b5.hex_70.Thm_GlobalTheory_CompanionTheory_BZShell_false_of_open_dual
-- name    : GlobalTheory.CompanionTheory.BZShell.false_of_open_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:41:06.054562+00:00
-- url     : https://prove2.me/theorems/b57053fa-02bc-5155-891d-6456ebea16b6
-- title:
--   BZShell: false of open dual
-- statement:
--   The BZShell construction uses the false of open dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FalseOfOpenParts.lean#L49-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FalseOfOpenParts.lean#L49-L126

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_1e.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingTwistedModulusStatement
import Definitions.hex_e0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalMirabolicInvariantPairingScalarStatement
import Definitions.hex_49.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionsEmbedCuspidalDerivativeStatement
import Definitions.hex_32.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateUnipotentPairingSchwartzStatement
import Definitions.hex_93.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingIteratedDerivativeStatement
import Definitions.hex_75.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingSegmentProductStatement
import Definitions.hex_6b.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalContragredientCentralCharacterStatement
import Definitions.hex_07.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FalseOfOpenParts
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShell

theorem GlobalTheory.CompanionTheory.BZShell.false_of_open_dual {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (m : ℕ) (σ : IrrRep (GL (Fin (m + 1)) k)) (hc : IsCuspidal σ.ρ) (R R' : MRep k (m + 1)) (hR' : IsSmooth R'.ρ)
    (B : R.V →ₗ[ℂ] R'.V →ₗ[ℂ] ℂ) (hB : ∀ p v v', B (R.ρ p v) (R'.ρ p v') = B v v')
    (hn : ∀ v, v ≠ 0 → ∃ v', B v v' ≠ 0)
    (ι : SchF k (m + 1) σ.V →ₗ[ℂ] R.V) (hι : Function.Injective ι) (hιs : ∀ x f, ι (shiftF x f) = R.ρ (uM (m + 1) x) (ι f))
    (hιg : ∀ g f, ι (actF ((gOf σ).tw (-1 / 2)).ρ g f) = R.ρ (levi k (m + 1) g) (ι f))
    (ι' : SchF k (m + 1) (smoothPart σ.ρ.dual) →ₗ[ℂ] R'.V) (hιs' : ∀ x f, ι' (shiftF x f) = R'.ρ (uM (m + 1) x) (ι' f))
    (hιg' : ∀ g f, ι' (actF (((gDual σ).tw (-1)).tw (-1 / 2)).ρ g f) = R'.ρ (levi k (m + 1) g) (ι' f))
    (hr : ∀ x v, R'.ρ (uM (m + 1) x) v - v ∈ LinearMap.range ι') : False := by sorry
