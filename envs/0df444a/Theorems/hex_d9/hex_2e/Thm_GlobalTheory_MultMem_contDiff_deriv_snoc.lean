-- Prove2me | Theorems.hex_d9.hex_2e.Thm_GlobalTheory_MultMem_contDiff_deriv_snoc
-- name    : GlobalTheory.MultMem.contDiff_deriv_snoc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:54:10.869042+00:00
-- url     : https://prove2.me/theorems/d92e4f62-10a4-502c-85cb-e13c713fb9c0
-- title:
--   Mult Mem: cont Diff deriv snoc
-- statement:
--   The Mult Mem construction uses the cont Diff deriv snoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContDiffDerivSnoc.lean#L85-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContDiffDerivSnoc.lean#L85-L113

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_e3.hex_54.Def_Formalism_LocalToGlobal_IndefiniteReal_IndefiniteWeightData
import Definitions.hex_3d.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeTupleStatement
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPow
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MultMem
variable {D : D7} (θ : InfFam D) (V : HSp D)
variable {θ V}

theorem GlobalTheory.MultMem.contDiff_deriv_snoc {k : ℕ} {F : (Fin (k + 1) → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ fun t : Fin k → ℝ => deriv (fun s : ℝ => F (Fin.snoc t s)) 0 := by sorry
