-- Prove2me | Theorems.hex_81.hex_20.Thm_Formalism_RepresentationBoundsCohomology_JN_wach_invariants_holds
-- name    : Formalism.RepresentationBoundsCohomology.JN.wach_invariants_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:17:43.04643+00:00
-- url     : https://prove2.me/theorems/81204aee-d842-4730-a47f-3cc054908dea
-- title:
--   JN: wach invariants holds
-- statement:
--   The JN construction uses the wach invariants holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/WachInvariantsHolds.lean#L10-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/WachInvariantsHolds.lean#L10-L116

import Definitions.hex_78.hex_1f.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_StatInvWach
import Definitions.hex_b3.hex_46.Def_Formalism_WachLatticeTwists_WachProductBases_WachConsequencesFurther
import Definitions.hex_ed.hex_6a.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_WachInvariantsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2

theorem Formalism.RepresentationBoundsCohomology.JN.wach_invariants_holds : StatInvWach := by sorry
