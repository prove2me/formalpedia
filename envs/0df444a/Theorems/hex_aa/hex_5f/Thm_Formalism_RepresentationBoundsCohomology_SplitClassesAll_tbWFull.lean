-- Prove2me | Theorems.hex_aa.hex_5f.Thm_Formalism_RepresentationBoundsCohomology_SplitClassesAll_tbWFull
-- name    : Formalism.RepresentationBoundsCohomology.SplitClassesAll.tbWFull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:08:21.74927+00:00
-- url     : https://prove2.me/theorems/aa5f5f3c-9749-51e5-b90f-915b88659c50
-- title:
--   Split Classes All: tb WFull
-- statement:
--   The Split Classes All construction uses the tb WFull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitClassesAll/SplitClassesProofs/HZeroFromWFull.lean#L10-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitClassesAll/SplitClassesProofs/HZeroFromWFull.lean#L10-L54

import Definitions.hex_3f.hex_86.Def_Formalism_WachLatticeTwists_SplitClassesAll_HZeroFromWFull
import Definitions.hex_59.hex_c5.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_H0WeightInvariants
import Definitions.hex_62.hex_08.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_HZeroFromWFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SplitClassesAll
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology Formalism.RepresentationBoundsCohomology.JT Polynomial

theorem Formalism.RepresentationBoundsCohomology.SplitClassesAll.tbWFull : StatTBWFull := by sorry
