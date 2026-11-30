-- Prove2me | Theorems.hex_9a.hex_87.Thm_Formalism_RepresentationBoundsCohomology_JN_gamma_sub_one_invariants_holds
-- name    : Formalism.RepresentationBoundsCohomology.JN.gamma_sub_one_invariants_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:12:41.796592+00:00
-- url     : https://prove2.me/theorems/9a8700b2-6b06-5eca-bf74-5218ce662748
-- title:
--   JN: gamma sub one invariants holds
-- statement:
--   The JN construction uses the gamma sub one invariants holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/GammaSubOneInvariantsHolds.lean#L10-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/GammaSubOneInvariantsHolds.lean#L10-L39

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

theorem Formalism.RepresentationBoundsCohomology.JN.gamma_sub_one_invariants_holds : GammaSubOneStatedForm := by sorry
