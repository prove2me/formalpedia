-- Prove2me | Theorems.hex_54.hex_51.Thm_GlobalTheory_InertSph_Scal_smul_eq_of_at
-- name    : GlobalTheory.InertSph.Scal.smul_eq_of_at
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:28:03.203908+00:00
-- url     : https://prove2.me/theorems/54511f18-2610-5246-abc8-261975ba4d3f
-- title:
--   Scal: smul eq of at
-- statement:
--   The Scal construction uses the smul eq of at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraceZeroAdeleUnitLatticeAtInertPlace.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraceZeroAdeleUnitLatticeAtInertPlace.lean#L66-L69

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensorLatticeAtPlaceIffFrameCoordinatesIntegr
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqNormCompletionTensorOfIsInertAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_93.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceZeroAdeleUnitLatticeAtInertPlace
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
open GlobalTheory GlobalTheory.InertSph GlobalTheory.InertSph.Scal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.InertSph.Scal.smul_eq_of_at {M : Type} [AddCommGroup M] [Module (AF F) M] {v : Pl F} {z : M} (hz : At (evFin F v) z)
    {a : AF F} (ha : evFin F v a = 1) : a • z = z := by sorry
