-- Prove2me | Theorems.hex_7d.hex_26.Thm_PositivityTheory_Rg_Sw_HSt_CKC_iterated_derivative_column_case
-- name    : PositivityTheory.Rg.Sw.HSt.CKC.iterated_derivative_column_case
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:17:20.533918+00:00
-- url     : https://prove2.me/theorems/7d263d14-0e01-5047-b54d-0542a9675dfe
-- title:
--   CKC: iterated derivative column case
-- statement:
--   The CKC construction uses the iterated derivative column case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CapelliDeterminantRisingFactorial.lean#L17-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CapelliDeterminantRisingFactorial.lean#L17-L76

import Mathlib
import Definitions.hex_05.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FderivDeterminantPowerColumnNeg
import Definitions.hex_cc.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_CayleyG
import Definitions.hex_e0.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_CayleyEq
import Definitions.hex_be.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CapelliDeterminantRisingFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CKC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.LVs.CK

theorem PositivityTheory.Rg.Sw.HSt.CKC.iterated_derivative_column_case (t : ℂ) (M : ℕ) (e : Equiv.Perm (Fin (M + 1))) (c : Fin (M + 1)) :
    iteratedFDeriv ℂ (M + 1) (fun y => fderiv ℂ (Hc (M + 1 + 1) t) y (Matrix.single 0 c.succ 1)) 0
        (fun k => Matrix.single k.succ (Equiv.Perm.decomposeFin.symm (c.succ, e) k.succ) 1) =
      -iteratedFDeriv ℂ (M + 1) (Hc (M + 1) t) 0 (fun k => Matrix.single k (e k) 1) := by sorry
