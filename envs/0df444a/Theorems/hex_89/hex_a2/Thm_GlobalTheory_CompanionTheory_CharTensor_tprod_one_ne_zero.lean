-- Prove2me | Theorems.hex_89.hex_a2.Thm_GlobalTheory_CompanionTheory_CharTensor_tprod_one_ne_zero
-- name    : GlobalTheory.CompanionTheory.CharTensor.tprod_one_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:38:58.144126+00:00
-- url     : https://prove2.me/theorems/89a29e73-8dbd-5ad4-9bee-83cc9dd868af
-- title:
--   Char Tensor: tprod one ne zero
-- statement:
--   The Char Tensor construction uses the tprod one ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetCuspidalSupportOfFunctional.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetCuspidalSupportOfFunctional.lean#L21-L24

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

theorem GlobalTheory.CompanionTheory.CharTensor.tprod_one_ne_zero (n : ℕ) : PiTensorProduct.tprod ℂ (fun _ : Fin n => (1 : ℂ)) ≠ 0 := by sorry
