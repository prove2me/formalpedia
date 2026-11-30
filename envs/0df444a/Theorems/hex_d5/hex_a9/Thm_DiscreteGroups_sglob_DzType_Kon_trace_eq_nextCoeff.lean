-- Prove2me | Theorems.hex_d5.hex_a9.Thm_DiscreteGroups_sglob_DzType_Kon_trace_eq_nextCoeff
-- name    : DiscreteGroups.sglob.DzType.Kon.trace_eq_nextCoeff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:29:21.278313+00:00
-- url     : https://prove2.me/theorems/d5a9936e-5808-5c12-babf-dc272829b9e6
-- title:
--   Kon: trace eq next Coeff
-- statement:
--   The Kon construction uses the trace eq next Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKLink.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKLink.lean#L12-L17

import Mathlib
import Definitions.hex_d6.hex_cd.Def_Development_DiscreteGroups_GlobalIrreducibility_MassEqZeroOfNotPrimary
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_fd.hex_ba.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKLink
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.GLq
open scoped IntermediateField
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon

theorem DiscreteGroups.sglob.DzType.Kon.trace_eq_nextCoeff {g n : ℕ} [Fact g.Prime] (hn : 0 < n) (y : Mt g n) :
    Matrix.trace y = -(LinearMap.charpoly (Matrix.toLin' y)).nextCoeff := by sorry
