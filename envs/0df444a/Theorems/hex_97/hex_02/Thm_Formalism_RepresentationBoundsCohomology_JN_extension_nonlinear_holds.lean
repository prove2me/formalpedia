-- Prove2me | Theorems.hex_97.hex_02.Thm_Formalism_RepresentationBoundsCohomology_JN_extension_nonlinear_holds
-- name    : Formalism.RepresentationBoundsCohomology.JN.extension_nonlinear_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:11:03.992773+00:00
-- url     : https://prove2.me/theorems/9702c8b4-776a-5906-94f2-d5a615ab172e
-- title:
--   JN: extension nonlinear holds
-- statement:
--   The JN construction uses the extension nonlinear holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/LiftCaseAHerrSources.lean#L25-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/LiftCaseAHerrSources.lean#L25-L65

import Definitions.hex_f5.hex_cc.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_LiftCaseAHerrSources
import Definitions.hex_2f.hex_52.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_InvariantsShortExact
import Definitions.hex_18.hex_35.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_GammaSubOneInvariantsHolds
import Definitions.hex_57.hex_da.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_LiftCaseAHerrSources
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

theorem Formalism.RepresentationBoundsCohomology.JN.extension_nonlinear_holds : StatExtNL := by sorry
