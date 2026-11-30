-- Prove2me | Theorems.hex_97.hex_a9.Thm_PositivityTheory_Groth_AltC_filter_mem_eq_of_sublist
-- name    : PositivityTheory.Groth.AltC.filter_mem_eq_of_sublist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:19:27.310673+00:00
-- url     : https://prove2.me/theorems/97a9a4a9-3035-50bc-a9a9-db8d8f7ea5cb
-- title:
--   Alt C: filter mem eq of sublist
-- statement:
--   The Alt C construction uses the filter mem eq of sublist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/AltComb.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/AltComb.lean#L10-L25

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_8d.hex_41.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_AltComb
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Zc.Cos
open PositivityTheory PositivityTheory.Groth PositivityTheory.Groth.AltC

theorem PositivityTheory.Groth.AltC.filter_mem_eq_of_sublist {α : Type*} [DecidableEq α] {l m : List α} (hs : l.Sublist m)
    (hm : m.Nodup) : m.filter (fun x => decide (x ∈ l)) = l := by sorry
