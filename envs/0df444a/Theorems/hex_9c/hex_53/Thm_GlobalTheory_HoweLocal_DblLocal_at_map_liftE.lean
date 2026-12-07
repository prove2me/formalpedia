-- Prove2me | Theorems.hex_9c.hex_53.Thm_GlobalTheory_HoweLocal_DblLocal_at_map_liftE
-- name    : GlobalTheory.HoweLocal.DblLocal.at_map_liftE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:19:33.856733+00:00
-- url     : https://prove2.me/theorems/9c534da1-3b11-5f55-a2a4-c8b4fa10bcef
-- title:
--   Dbl Local: at map lift E
-- statement:
--   The Dbl Local construction uses the at map lift E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDblLocal.lean#L119-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDblLocal.lean#L119-L127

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
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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

theorem GlobalTheory.HoweLocal.DblLocal.at_map_liftE (v : Pl F) {a b : Type} (x : Matrix a b (Fv F v ⊗[F] E)) : At (evFin F v) (x.map (liftE v)) := by sorry
