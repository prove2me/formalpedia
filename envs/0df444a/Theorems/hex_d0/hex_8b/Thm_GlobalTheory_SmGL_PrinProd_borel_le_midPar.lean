-- Prove2me | Theorems.hex_d0.hex_8b.Thm_GlobalTheory_SmGL_PrinProd_borel_le_midPar
-- name    : GlobalTheory.SmGL.PrinProd.borel_le_midPar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:16:47.629833+00:00
-- url     : https://prove2.me/theorems/d08b4a32-62c6-5a52-85a8-95f764f80699
-- title:
--   Prin Prod: borel le mid Par
-- statement:
--   The Prin Prod construction uses the borel le mid Par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrincipalSeriesAppendEquivParabolicProduct.lean#L170-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrincipalSeriesAppendEquivParabolicProduct.lean#L170-L174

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
variable {r t : ℕ}

theorem GlobalTheory.SmGL.PrinProd.borel_le_midPar : parab k (points (Fin (r + t))) ≤ midPar k r t := by sorry
