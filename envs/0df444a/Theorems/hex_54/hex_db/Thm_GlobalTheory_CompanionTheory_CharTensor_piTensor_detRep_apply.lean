-- Prove2me | Theorems.hex_54.hex_db.Thm_GlobalTheory_CompanionTheory_CharTensor_piTensor_detRep_apply
-- name    : GlobalTheory.CompanionTheory.CharTensor.piTensor_detRep_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:38:42.711955+00:00
-- url     : https://prove2.me/theorems/54db8c55-7de8-51c5-8662-2deb75eb337a
-- title:
--   Char Tensor: pi Tensor det Rep apply
-- statement:
--   The Char Tensor construction uses the pi Tensor det Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetCuspidalSupportOfFunctional.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetCuspidalSupportOfFunctional.lean#L11-L19

import Mathlib
import Definitions.hex_08.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_GenericPrincipalSeries_GenericPrincipalSeries
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_03.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetCuspidalSupportOfFunctional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CharTensor

theorem GlobalTheory.CompanionTheory.CharTensor.piTensor_detRep_apply {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {n : ℕ} (ξ : Fin n → (kˣ →* ℂˣ)) (t : ∀ _ : Fin n, GL (Fin 1) k)
    (y : PiTensorProduct ℂ fun _ : Fin n => ℂ) :
    piTensor (fun a => detRep (Fin 1) (ξ a)) t y = PositivityTheory.Lbc.torusChar ξ t • y := by sorry
