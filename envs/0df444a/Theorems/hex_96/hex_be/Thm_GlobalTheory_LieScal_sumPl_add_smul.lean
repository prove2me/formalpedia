-- Prove2me | Theorems.hex_96.hex_be.Thm_GlobalTheory_LieScal_sumPl_add_smul
-- name    : GlobalTheory.LieScal.sumPl_add_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:36.442895+00:00
-- url     : https://prove2.me/theorems/96beafbb-b40f-5ede-a87c-7780243498b8
-- title:
--   Lie Scal: sum Pl add smul
-- statement:
--   The Lie Scal construction uses the sum Pl add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieScalar.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieScalar.lean#L14-L26

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_38.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSchrodingerCompatibilityStatement
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationUnitaryStandardCharacterStatement
import Definitions.hex_96.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanFrameCharacterFactorizationStatement
import Definitions.hex_18.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieScalar
import Theorems.hex_5c.hex_db.Thm_GlobalTheory_ArchRep_sumPl_add_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.LieScal

theorem GlobalTheory.LieScal.sumPl_add_smul {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (L : ∀ w, Module.End ℂ (V w)) (a : ι → ℂ) :
    sumPl (fun w => L w + a w • (1 : Module.End ℂ (V w))) = sumPl L + (∑ w, a w) • (1 : Module.End ℂ (⨂[ℂ] i, V i)) := by sorry
