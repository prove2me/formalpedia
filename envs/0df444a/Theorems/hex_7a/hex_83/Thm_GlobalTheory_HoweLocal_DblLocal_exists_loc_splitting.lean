-- Prove2me | Theorems.hex_7a.hex_83.Thm_GlobalTheory_HoweLocal_DblLocal_exists_loc_splitting
-- name    : GlobalTheory.HoweLocal.DblLocal.exists_loc_splitting
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:20:38.322229+00:00
-- url     : https://prove2.me/theorems/7a835f5a-e407-5deb-96d4-b04932325941
-- title:
--   Dbl Local: exists loc splitting
-- statement:
--   The Dbl Local construction uses the exists loc splitting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDblLocal.lean#L290-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDblLocal.lean#L290-L336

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
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open scoped GlobalTheory.VacAny
variable {κ : Type} [Fintype κ]
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem GlobalTheory.HoweLocal.DblLocal.exists_loc_splitting (σ : E →ₐ[F] E) (v : Pl F) {ξ : AE F E} {JA : Matrix α α (AE F E)} {J : Matrix β β (AE F E)}
    {ξL : Fv F v ⊗[F] E} {JAL : Matrix α α (Fv F v ⊗[F] E)} {JL : Matrix β β (Fv F v ⊗[F] E)}
    (hJ : J.map (compFin F E v) = JL) (d : Darboux (symp (R := AF F) (cA σ) ξ JA J) κ) {ψ : AddChar (AF F) ℂ}
    (hψ : IsStd ψ) {om : UG (cA σ) J →* Module.End ℂ ((κ → AF F) → ℂ)}
    (hS : IsUSplitting (adeleClass F) ψ d (actB (cA σ)) om)
    (co : Darboux (symp (R := Fv F v) (cv σ v) ξL JAL JL) κ) (hco : ∀ x, co.e x = locCo d v (x.map (liftE v))) :
    ∃ omL : UG (cv σ v) JL →* Module.End ℂ ((κ → Fv F v) → ℂ),
      (∀ g, ∀ φ ∈ SB (κ → Fv F v), Acts (evFin F v) (om (liftU σ v hJ g)) φ (omL g φ)) ∧
      IsUSplitting (sbClass (Fv F v)) (psiAt ψ v) co (actB (cv σ v)) omL := by sorry
