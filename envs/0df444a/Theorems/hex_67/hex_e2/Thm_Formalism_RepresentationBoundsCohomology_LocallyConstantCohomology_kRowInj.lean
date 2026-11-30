-- Prove2me | Theorems.hex_67.hex_e2.Thm_Formalism_RepresentationBoundsCohomology_LocallyConstantCohomology_kRowInj
-- name    : Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology.kRowInj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:27:12.033014+00:00
-- url     : https://prove2.me/theorems/67e24aae-b864-4821-89a2-7aa91436e3f6
-- title:
--   Locally Constant Cohomology: k Row Inj
-- statement:
--   The Locally Constant Cohomology construction uses the k Row Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/ShapeRowIsomorphisms/ShapeRowProofs/BkInRow.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/ShapeRowIsomorphisms/ShapeRowProofs/BkInRow.lean#L32-L35

import Definitions.hex_39.hex_19.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_StatBKInIso
import Definitions.hex_18.hex_2b.Def_Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_PropLocGKOf
import Definitions.hex_83.hex_96.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_ShapeRowProofs_BkInRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.T2
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc RealLatG fracBilinear)
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology

theorem Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology.kRowInj : StatKRowInj := by sorry
