-- Prove2me | Theorems.hex_67.hex_45.Thm_Formalism_L2_DIV_oneMap_of_coord
-- name    : Formalism.L2.DIV.oneMap_of_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:06:49.65877+00:00
-- url     : https://prove2.me/theorems/67454864-de3b-5425-8a29-d051f9ec17ae
-- title:
--   DIV: one Map of coord
-- statement:
--   The DIV construction uses the one Map of coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L33-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L33-L50

import Mathlib
import Definitions.hex_b4.hex_fa.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEight
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_61.hex_72.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_DivisionAdmissibleFamilyOfData
import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Definitions.hex_e8.hex_4d.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ShiftIdealSgFl
import Definitions.hex_fb.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ServJointF
import Definitions.hex_9c.hex_33.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Col
import Definitions.hex_15.hex_65.Def_Formalism_SharpRestriction_Divisibility_HookProducts_RBTieOp
import Definitions.hex_15.hex_2c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_RBTieMu
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.L2.DIV.oneMap_of_coord (A Rr : Formalism.BasicNotions.HLat K) {d n : ℕ}
    (Nc : Submodule (𝓞 K) (Fin d → K)) (Rc : Submodule (𝓞 K) (Fin n → K))
    (eN : (Fin d → K) ≃ₗ[K] A.V) (eR : (Fin n → K) ≃ₗ[K] Rr.V)
    (hN : A.L = Nc.map ((eN : (Fin d → K) →ₗ[K] A.V).restrictScalars (𝓞 K)))
    (hR : Rr.L = Rc.map ((eR : (Fin n → K) →ₗ[K] Rr.V).restrictScalars (𝓞 K)))
    (Bk : A.V →ₗ[K] Module.Dual K Rr.V) (B : (Fin d → K) →ₗ[K] Module.Dual K (Fin n → K))
    (hB : ∀ x y, Bk (eN x) (eR y) = B x y)
    (h1 : ∀ φ ∈ Nc, B φ ∈ Formalism.HN.dualLat Rc) :
    A.L.map (Bk.restrictScalars (𝓞 K)) ≤ Formalism.HN.dualLat Rr.L := by sorry
