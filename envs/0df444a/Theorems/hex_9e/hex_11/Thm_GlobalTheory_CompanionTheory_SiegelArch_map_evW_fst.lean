-- Prove2me | Theorems.hex_9e.hex_11.Thm_GlobalTheory_CompanionTheory_SiegelArch_map_evW_fst
-- name    : GlobalTheory.CompanionTheory.SiegelArch.map_evW_fst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:13:20.21567+00:00
-- url     : https://prove2.me/theorems/9e11467c-8e2f-5dad-bbfb-cab82d06a86a
-- title:
--   Siegel Arch: map ev W fst
-- statement:
--   The Siegel Arch construction uses the map ev W fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProjArchOfInfEmbArchPi.lean#L164-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProjArchOfInfEmbArchPi.lean#L164-L170

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_8b.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdaptedMajorant
import Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqDiagonalOfUpperTriangularOfUnitary
import Definitions.hex_51.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjArchOfInfEmbArchPi
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelArch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} {w : InfinitePlace F}

theorem GlobalTheory.CompanionTheory.SiegelArch.map_evW_fst (w : InfinitePlace F) (z : AF F ⊗[F] E) :
    Algebra.TensorProduct.map (GlobalTheory.AutFunCompare.evW w) (AlgHom.id F E)
      (Algebra.TensorProduct.map (fstA F) (AlgHom.id F E) z) = compInf F E w z := by sorry
