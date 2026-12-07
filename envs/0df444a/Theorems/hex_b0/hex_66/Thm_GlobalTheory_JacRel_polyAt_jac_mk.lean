-- Prove2me | Theorems.hex_b0.hex_66.Thm_GlobalTheory_JacRel_polyAt_jac_mk
-- name    : GlobalTheory.JacRel.polyAt_jac_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:11:19.617858+00:00
-- url     : https://prove2.me/theorems/b066c77c-c7eb-5086-9d54-7cf854293364
-- title:
--   Jac Rel: poly At jac mk
-- statement:
--   The Jac Rel construction uses the poly At jac mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LanglandsLemmaUnitaryLocal.lean#L29-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LanglandsLemmaUnitaryLocal.lean#L29-L43

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_27.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalComponentConstantTermStatement
import Definitions.hex_2d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalComponentConstantTerm
import Definitions.hex_c6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicSubScalarMul
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_a8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LanglandsLemmaUnitaryLocal
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.JacRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  {n : Type} [Fintype n] [DecidableEq n] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.JacRel.polyAt_jac_mk (e : (Σ a, m a) ≃ n) (π : Representation ℂ (GL n k) V) (s : Levi k m) (L : List ℂ) (v : V) :
    polyAt (jac e π s) L (Submodule.Quotient.mk v) =
      ((((deltaHalf k m s : ℂˣ) : ℂ)⁻¹) ^ L.length) •
        Submodule.Quotient.mk (polyAt (π (leviEmb k e s)) (L.map fun c => c * (deltaHalf k m s : ℂ)) v) := by sorry
