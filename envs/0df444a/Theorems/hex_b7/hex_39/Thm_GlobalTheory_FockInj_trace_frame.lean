-- Prove2me | Theorems.hex_b7.hex_39.Thm_GlobalTheory_FockInj_trace_frame
-- name    : GlobalTheory.FockInj.trace_frame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:17:25.308529+00:00
-- url     : https://prove2.me/theorems/b7391aaa-53e5-5255-a3b8-764de5ca775b
-- title:
--   Fock Inj: trace frame
-- statement:
--   The Fock Inj construction uses the trace frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockVectorsOfThetaDatumInjective.lean#L143-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockVectorsOfThetaDatumInjective.lean#L143-L156

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_8f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDerivativeCommutatorRelation
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_be.hex_97.Def_ReciprocityTheory_SemistableReduction_AlgebraicIndependentOfDerivations
import Definitions.hex_2a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsOfThetaDatumInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockInj

theorem GlobalTheory.FockInj.trace_frame {m n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (F' : Matrix (Fin m) (Fin m) ℂ) (hF : IsUnit F)
    (hF' : IsUnit F') (ε : Fin n → Bool) (ε' : Fin m → Bool) (x y : Matrix (Fin m) (Fin n) ℂ) :
    trace ((Fᴴ * Formalism.REAL.Jm ε * F)⁻¹ * (F'⁻¹ * y * F)ᴴ * (F'ᴴ * Formalism.REAL.Jm ε' * F') * (F'⁻¹ * x * F)) =
      trace (Formalism.REAL.Jm ε * yᴴ * Formalism.REAL.Jm ε' * x) := by sorry
