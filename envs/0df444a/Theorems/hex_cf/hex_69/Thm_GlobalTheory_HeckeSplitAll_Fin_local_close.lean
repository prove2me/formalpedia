-- Prove2me | Theorems.hex_cf.hex_69.Thm_GlobalTheory_HeckeSplitAll_Fin_local_close
-- name    : GlobalTheory.HeckeSplitAll.Fin.local_close
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:15:16.437774+00:00
-- url     : https://prove2.me/theorems/cf694ea3-486f-559d-bb08-b45c2c0bf8bf
-- title:
--   Fin: local close
-- statement:
--   The Fin construction uses the local close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsFinPartOneMulInvMemHeckeSplitCongruence.lean#L58-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsFinPartOneMulInvMemHeckeSplitCongruence.lean#L58-L71

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinPartOneMulInvMemHeckeSplitCongruence
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitAll GlobalTheory.HeckeSplitAll.Fin
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.HeckeSplitAll.Fin.local_close {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {s y n m : K}
    (hs : s ≠ 0) (hm : v m ≤ v s) (hm1 : v m ≤ 1) (hlt : v (n * m) < 1) (hy : v (y - s) ≤ v (n * m * m)) :
    v (s * y⁻¹) = 1 ∧ v (s * y⁻¹ - 1) ≤ v n := by sorry
