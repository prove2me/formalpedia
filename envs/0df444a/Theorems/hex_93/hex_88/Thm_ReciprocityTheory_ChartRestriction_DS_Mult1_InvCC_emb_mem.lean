-- Prove2me | Theorems.hex_93.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_emb_mem
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.emb_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:45:06.775033+00:00
-- url     : https://prove2.me/theorems/93887ec8-cbd3-5949-9d4a-c467e7db431f
-- title:
--   Inv CC: emb mem
-- statement:
--   The Inv CC construction uses the emb mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCA.lean#L289-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCA.lean#L289-L294

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_0d.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCA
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.emb_mem {a : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (h : aᴴ * Hb k * a = Hb k) : embWb k r a ∈ GV k r := by sorry
