-- Prove2me | Theorems.hex_71.hex_73.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_psiG_mul__ff0f11fa579d
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_psiG_mul__ff0f11fa579d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:40:53.662735+00:00
-- url     : https://prove2.me/theorems/7173a5ed-566f-5e44-8ee3-b7aecb564020
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Mult1 psi G mul  ff0f11fa579d: P2 M Reciprocity Theory Chart Restriction DS Mult1 psi G mul  ff0f11fa579d
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Mult1 psi G mul  ff0f11fa579d construction uses the P2 M Reciprocity Theory Chart Restriction DS Mult1 psi G mul  ff0f11fa579d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSchurGA.lean#L341-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSchurGA.lean#L341-L343

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_26.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurGA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
variable {k r : ℕ}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_psiG_mul__ff0f11fa579d (u x : Formalism.REAL.UJ (epsG k r)) : psiG k r (u * x) = lmulM (psiM k r u) (psiG k r x) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Mult1».«psiG_mul'» := P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_psiG_mul__ff0f11fa579d
