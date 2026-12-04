-- Prove2me | Theorems.hex_57.hex_74.Thm_GlobalTheory_StdFrames_int_of_spans
-- name    : GlobalTheory.StdFrames.int_of_spans
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:39:02.42949+00:00
-- url     : https://prove2.me/theorems/5774fffa-61e7-5637-907d-452967fd9900
-- title:
--   Std Frames: int of spans
-- statement:
--   The Std Frames construction uses the int of spans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatSelfDualOfUnimod.lean#L143-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatSelfDualOfUnimod.lean#L143-L164

import Mathlib
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_2a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RightInvariantOfFiniteCovolume
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameIntegralGramMatrix
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.UG
variable {A : Type} [CommRing A]

theorem GlobalTheory.StdFrames.int_of_spans (S : Subring A) {n : ℕ} {δ : A} (hδ : δ ∈ S) (β M : GL (Fin n) A)
    (h : ∀ x : Fin n → A, (∀ i, δ * ((β⁻¹).val *ᵥ x) i ∈ S) ↔
      ∃ c : Fin n → A, (∀ a, c a ∈ S) ∧ ∀ i, δ * x i = δ * (M.val *ᵥ c) i) :
    (∀ i j, δ * (β⁻¹ * M).val i j ∈ S) ∧ ∀ i j, δ * (M⁻¹ * β).val i j ∈ S := by sorry
