-- Prove2me | Theorems.hex_5a.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_isClosedEmbedding_psiG
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.isClosedEmbedding_psiG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:10:13.373834+00:00
-- url     : https://prove2.me/theorems/5ae77844-0704-48c9-a392-56def84783f1
-- title:
--   Mult1: is Closed Embedding psi G
-- statement:
--   The Mult1 construction uses the is Closed Embedding psi G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSchurGA.lean#L293-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSchurGA.lean#L293-L293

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.isClosedEmbedding_psiG (k r : ℕ) : IsClosedEmbedding (psiG k r) := by sorry
