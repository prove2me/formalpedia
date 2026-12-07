-- Prove2me | Theorems.hex_6a.hex_52.Thm_GlobalTheory_ThK_IsoPhase_hTens_pure
-- name    : GlobalTheory.ThK.IsoPhase.hTens_pure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:11:56.872096+00:00
-- url     : https://prove2.me/theorems/6a52b1ba-a2dd-5a2e-90e1-8378a3da10d7
-- title:
--   Iso Phase: h Tens pure
-- statement:
--   The Iso Phase construction uses the h Tens pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLinearHeightForm.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLinearHeightForm.lean#L13-L27

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLinearHeightForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.IsoPhase

theorem GlobalTheory.ThK.IsoPhase.hTens_pure {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A) {α β : Type} [Fintype α] [Fintype β]
    (JA : Matrix α α A) (JB : Matrix β β A) (a a' : α → A) (b y : β → A) :
    hTens c JA JB (Matrix.vecMulVec a b) (Matrix.vecMulVec a' y) =
      (a ⬝ᵥ JA *ᵥ (fun k => c (a' k))) * (b ⬝ᵥ JB *ᵥ (fun l => c (y l))) := by sorry
