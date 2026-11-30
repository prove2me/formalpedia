-- Prove2me | Theorems.hex_87.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_PG_conjTranspose
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.PG_conjTranspose
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:47:55.986132+00:00
-- url     : https://prove2.me/theorems/87337f73-6712-54ed-b1ec-0dee4b96afa4
-- title:
--   Mult1: PG conj Transpose
-- statement:
--   The Mult1 construction uses the PG conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSchurGA.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSchurGA.lean#L61-L66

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.PG_conjTranspose (k r : ℕ) : (PG k r)ᴴ = PG k r := by sorry
