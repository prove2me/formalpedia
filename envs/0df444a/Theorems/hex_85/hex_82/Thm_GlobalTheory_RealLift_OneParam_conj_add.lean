-- Prove2me | Theorems.hex_85.hex_82.Thm_GlobalTheory_RealLift_OneParam_conj_add
-- name    : GlobalTheory.RealLift.OneParam.conj_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:36:39.281109+00:00
-- url     : https://prove2.me/theorems/8582a436-bbfe-5dcf-97ef-d005af1d977d
-- title:
--   One Param: conj add
-- statement:
--   The One Param construction uses the conj add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieElementsGenerateOneParamLines.lean#L307-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieElementsGenerateOneParamLines.lean#L307-L312

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.OneParam
open scoped Matrix
variable {β : Type} [Fintype β] [DecidableEq β] {R S : ℕ}

theorem GlobalTheory.RealLift.OneParam.conj_add {C : Matrix β (Ix R S) ℂ} {C' : Matrix (Ix R S) β ℂ} (hL : C' * C = 1) (Y : Mat R S) (s t : ℝ) :
    C * NormedSpace.exp ((s + t) • Y) * C' =
      (C * NormedSpace.exp (s • Y) * C') * (C * NormedSpace.exp (t • Y) * C') := by sorry
