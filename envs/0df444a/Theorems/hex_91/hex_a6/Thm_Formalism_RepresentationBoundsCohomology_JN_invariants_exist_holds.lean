-- Prove2me | Theorems.hex_91.hex_a6.Thm_Formalism_RepresentationBoundsCohomology_JN_invariants_exist_holds
-- name    : Formalism.RepresentationBoundsCohomology.JN.invariants_exist_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:12:27.533233+00:00
-- url     : https://prove2.me/theorems/91a6c375-74d8-5c77-b6da-9610fbcccc13
-- title:
--   JN: invariants exist holds
-- statement:
--   The JN construction uses the invariants exist holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/GammaSubOneInvariantsHolds.lean#L72-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/GammaSubOneInvariantsHolds.lean#L72-L127

import Definitions.hex_f2.hex_34.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_GammaSubOneStatedForm
import Definitions.hex_b3.hex_46.Def_Formalism_WachLatticeTwists_WachProductBases_WachConsequencesFurther
import Definitions.hex_18.hex_35.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_GammaSubOneInvariantsHolds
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

theorem Formalism.RepresentationBoundsCohomology.JN.invariants_exist_holds : StatInvExists := by sorry
