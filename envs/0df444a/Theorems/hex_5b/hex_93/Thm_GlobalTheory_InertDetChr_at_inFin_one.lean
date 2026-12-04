-- Prove2me | Theorems.hex_5b.hex_93.Thm_GlobalTheory_InertDetChr_at_inFin_one
-- name    : GlobalTheory.InertDetChr.at_inFin_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:47:32.699422+00:00
-- url     : https://prove2.me/theorems/5b93f995-2535-5e8c-8b6c-372227068ff4
-- title:
--   Inert Det Chr: at in Fin one
-- statement:
--   The Inert Det Chr construction uses the at in Fin one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComparisonCharacterDetEqOneInertPlace.lean#L60-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComparisonCharacterDetEqOneInertPlace.lean#L60-L69

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_ab.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterFinitePlaceComponentEqOfInert
import Definitions.hex_0b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonCharacterDetEqOneInertPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertDetChr
open GlobalTheory.LFun GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.InertDetChr.at_inFin_one (v : Pl F) : At (evFin F v) (inFin v (1 : Fv F v)) := by sorry
