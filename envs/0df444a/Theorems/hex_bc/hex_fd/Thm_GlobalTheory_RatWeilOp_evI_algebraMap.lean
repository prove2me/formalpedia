-- Prove2me | Theorems.hex_bc.hex_fd.Thm_GlobalTheory_RatWeilOp_evI_algebraMap
-- name    : GlobalTheory.RatWeilOp.evI_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:56:00.653428+00:00
-- url     : https://prove2.me/theorems/bcfdfbb9-ecf2-5497-b164-d560702a2f39
-- title:
--   Rat Weil Op: ev I algebra Map
-- statement:
--   The Rat Weil Op construction uses the ev I algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasRationalWeilOperatorLeviBlock.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasRationalWeilOperatorLeviBlock.lean#L69-L70

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_3a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasRationalWeilOperatorLeviBlock
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.RatWeilOp
variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.RatWeilOp.evI_algebraMap (c : F) : evI F (algebraMap F (AF F) c) = mixedEmbedding F c := by sorry
