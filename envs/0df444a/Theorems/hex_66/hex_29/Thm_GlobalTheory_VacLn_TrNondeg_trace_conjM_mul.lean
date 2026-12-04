-- Prove2me | Theorems.hex_66.hex_29.Thm_GlobalTheory_VacLn_TrNondeg_trace_conjM_mul
-- name    : GlobalTheory.VacLn.TrNondeg.trace_conjM_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:01:09.410379+00:00
-- url     : https://prove2.me/theorems/6629f6ff-8ff1-5237-a41a-75f6581ce97a
-- title:
--   Tr Nondeg: trace conj M mul
-- statement:
--   The Tr Nondeg construction uses the trace conj M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTracePairingBilinearNondegenerate.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTracePairingBilinearNondegenerate.lean#L26-L34

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_66.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTracePairingBilinearNondegenerate
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.VacLn
noncomputable section
open GlobalTheory GlobalTheory.VacLn GlobalTheory.VacLn.TrNondeg

theorem GlobalTheory.VacLn.TrNondeg.trace_conjM_mul {F : Type} [Field F] [NumberField F] (z : mixedEmbedding.mixedSpace F) :
    Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (conjM z * z) =
      ∑ w, z.1 w ^ 2 + ∑ w, 2 * Complex.normSq (z.2 w) := by sorry
