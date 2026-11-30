-- Prove2me | Theorems.hex_4d.hex_87.Thm_GlobalTheory_SmGL_PrinProd_val_dg
-- name    : GlobalTheory.SmGL.PrinProd.val_dg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:12:54.197869+00:00
-- url     : https://prove2.me/theorems/4d87ebfe-f9ad-55d2-b47f-103dc9a1271a
-- title:
--   Prin Prod: val dg
-- statement:
--   The Prin Prod construction uses the val dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrincipalSeriesAppendEquivParabolicProduct.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrincipalSeriesAppendEquivParabolicProduct.lean#L28-L32

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyInv
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalSeriesAppendEquivParabolicProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel Topology Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.PrinProd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SmGL.PrinProd.val_dg {n : ℕ} (p : parab k (points (Fin n))) (i : Fin n) :
    (dg p i : k) = (p : GL (Fin n) k).val i i := by sorry
