-- Prove2me | Theorems.hex_c6.hex_ae.Thm_GlobalTheory_UnitaryClasses_SgnConj_map_invEquiv
-- name    : GlobalTheory.UnitaryClasses.SgnConj.map_invEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:19:42.357008+00:00
-- url     : https://prove2.me/theorems/c6ae0a9a-1cf6-5dde-8fc9-ef7e6d4ba83d
-- title:
--   Sgn Conj: map inv Equiv
-- statement:
--   The Sgn Conj construction uses the map inv Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SesquilinearDetOrdSignOnKernelConjGL.lean#L131-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SesquilinearDetOrdSignOnKernelConjGL.lean#L131-L135

import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_62.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SesquilinearDetOrdSignOnKernelConjGL
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.UnitaryClasses GlobalTheory.UnitaryClasses.SgnConj
variable {K : Type} [Field K]

theorem GlobalTheory.UnitaryClasses.SgnConj.map_invEquiv {n : ℕ} (Q : K[X]) (a k : GL (Fin n) K) :
    (LinearMap.ker (Matrix.toLin' (aeval a.val Q))).map (invEquiv k : (Fin n → K) →ₗ[K] (Fin n → K)) =
      LinearMap.ker (Matrix.toLin' (aeval (k⁻¹ * a * k).val Q)) := by sorry
