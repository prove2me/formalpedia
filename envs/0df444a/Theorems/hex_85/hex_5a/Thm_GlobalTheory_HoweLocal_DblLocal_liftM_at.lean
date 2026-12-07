-- Prove2me | Theorems.hex_85.hex_5a.Thm_GlobalTheory_HoweLocal_DblLocal_liftM_at
-- name    : GlobalTheory.HoweLocal.DblLocal.liftM_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:19:31.145267+00:00
-- url     : https://prove2.me/theorems/855a77ff-c9f1-572b-ace6-8bef63fe3720
-- title:
--   Dbl Local: lift M at
-- statement:
--   The Dbl Local construction uses the lift M at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDblLocal.lean#L156-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDblLocal.lean#L156-L158

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_35.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftMatMapSelf
import Definitions.hex_ff.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommOff
import Definitions.hex_2d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryElementActsLocalOperatorAtPlace
import Definitions.hex_7a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedDiagonalIntegralLinearForm
import Definitions.hex_8c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalUnitaryActionPreserves
import Definitions.hex_29.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DistribHaarCharSupportedIdeleEqLocalAbsValue
import Definitions.hex_a5.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePlaceComponentAdeleNormEqLocalNorm
import Definitions.hex_10.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelParabolicLeviInverseQuotientDetNorm
import Definitions.hex_f3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalGlEmbeddingTheta
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDblCoordDblD
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilObjectsInhabited
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_7a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDblLocal
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweLocal
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.HoweLocal GlobalTheory.HoweLocal.DblLocal
open MeasureTheory GlobalTheory.HoweLocal GlobalTheory.LatVac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {β : Type} [Fintype β] [DecidableEq β]

theorem GlobalTheory.HoweLocal.DblLocal.liftM_at (v : Pl F) (h : Matrix β β (Fv F v ⊗[F] E)) : At (evFin F v) (liftM v β h - 1) := by sorry
