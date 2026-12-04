-- Prove2me | Theorems.hex_db.hex_36.Thm_GlobalTheory_ArchHeisPure_evHom_apply
-- name    : GlobalTheory.ArchHeisPure.evHom_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:40:35.648232+00:00
-- url     : https://prove2.me/theorems/db3659b7-4299-5242-b056-0db8d90c8083
-- title:
--   Arch Heis Pure: ev Hom apply
-- statement:
--   The Arch Heis Pure construction uses the ev Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergRhoArchimedeanAdelicPureTensor.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergRhoArchimedeanAdelicPureTensor.lean#L36-L36

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_4c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormSmulLeftLinearPhaseLe
import Definitions.hex_93.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergRhoArchimedeanAdelicPureTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
noncomputable section
open GlobalTheory GlobalTheory.ArchHeisPure
open scoped Classical Matrix
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ArchHeisPure.evHom_apply (a : AF F) : evHom F a = evI F a := by sorry
