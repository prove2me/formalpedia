-- Prove2me | Theorems.hex_80.hex_dc.Thm_PI_UnitaryGroupMassFormula_CntFormula_delta_zero
-- name    : PI.UnitaryGroupMassFormula.CntFormula.delta_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:01:33.850705+00:00
-- url     : https://prove2.me/theorems/80dc81b2-e050-5317-9d5e-fa35837644a0
-- title:
--   Cnt Formula: delta zero
-- statement:
--   The Cnt Formula construction uses the delta zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OFRepFin.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OFRepFin.lean#L36-L42

import Mathlib
import Definitions.hex_b7.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnipotentIntegralPreservesLattice
import Definitions.hex_e8.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.delta_zero {K : Type} [Field K] [StarRing K] {r : ℕ} (β Δ : Matrix (Fin r) (Fin (r + 1)) K)
    (R : Matrix (Fin (r + 1)) (Fin r) K) (hR : β * R = 1) (hΔR : Δ * R = 0)
    (hM : Δ.conjTranspose * β + β.conjTranspose * Δ = 0) : Δ = 0 := by sorry
