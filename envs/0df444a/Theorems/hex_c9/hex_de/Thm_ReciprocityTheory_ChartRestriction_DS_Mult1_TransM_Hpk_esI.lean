-- Prove2me | Theorems.hex_c9.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TransM_Hpk_esI
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.TransM.Hpk_esI
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:55:25.375232+00:00
-- url     : https://prove2.me/theorems/c9de0bb7-e654-5303-9893-93694cf121b1
-- title:
--   Trans M: Hpk es I
-- statement:
--   The Trans M construction uses the Hpk es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JTransMB.lean#L127-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JTransMB.lean#L127-L136

import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Definitions.hex_44.hex_24.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JTransMB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1.TransM
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.TransM.Hpk_esI (a : Fin r) (l : Fin (2 * r + k + 1)) : Hpk k r (esI k r a) l = if l = eI k r a then 1 else 0 := by sorry
