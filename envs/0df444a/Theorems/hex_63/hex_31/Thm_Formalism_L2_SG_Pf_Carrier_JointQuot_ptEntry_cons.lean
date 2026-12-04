-- Prove2me | Theorems.hex_63.hex_31.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_ptEntry_cons
-- name    : Formalism.L2.SG.Pf.Carrier.JointQuot.ptEntry_cons
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:34:41.810081+00:00
-- url     : https://prove2.me/theorems/6331dbc0-a1eb-5d2f-b162-10bf6acc1835
-- title:
--   Joint Quot: pt Entry cons
-- statement:
--   The Joint Quot construction uses the pt Entry cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotRel.lean#L164-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotRel.lean#L164-L166

import Mathlib
import Definitions.hex_1e.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuot
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_a0.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
variable {K : Type*} [Zero K]

theorem Formalism.L2.SG.Pf.Carrier.JointQuot.ptEntry_cons (t : K) (s : ℕ) (bs : List (K × ℕ)) (i j : ℕ) :
    ptEntry ((t, s) :: bs) i j = if i < s ∧ j < s then (if i + j + 1 = s then t else 0)
      else if s ≤ i ∧ s ≤ j then ptEntry bs (i - s) (j - s) else 0 := by sorry
