-- Prove2me | Theorems.hex_79.hex_4c.Thm_Formalism_RepresentationBoundsCohomology_SF_realization_all_second_form
-- name    : Formalism.RepresentationBoundsCohomology.SF.realization_all_second_form
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:21:44.414911+00:00
-- url     : https://prove2.me/theorems/794cf10e-1a00-5e88-914a-1e4d4bd3d776
-- title:
--   SF: realization all second form
-- statement:
--   The SF construction uses the realization all second form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/TopAllF.lean#L116-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/TopAllF.lean#L116-L162

import Definitions.hex_93.hex_b9.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_TopWAF
import Definitions.hex_4e.hex_b7.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TopAll
import Definitions.hex_0c.hex_e5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_TopAllF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.T2 Formalism.RepresentationBoundsCohomology.FIN
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop cupFG IsCycOn)
set_option maxHeartbeats 8000000

theorem Formalism.RepresentationBoundsCohomology.SF.realization_all_second_form : StatRealAll2F := by sorry
