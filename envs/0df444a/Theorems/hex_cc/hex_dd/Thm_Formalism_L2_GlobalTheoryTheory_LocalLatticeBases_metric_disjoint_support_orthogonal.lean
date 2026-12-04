-- Prove2me | Theorems.hex_cc.hex_dd.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_metric_disjoint_support_orthogonal
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.metric_disjoint_support_orthogonal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:57:34.256275+00:00
-- url     : https://prove2.me/theorems/ccdd4a77-9fe3-5687-aeb0-77ef0cea4b69
-- title:
--   Local Lattice Bases: metric disjoint support orthogonal
-- statement:
--   The Local Lattice Bases construction uses the metric disjoint support orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/MetricDisjointSupportOrthogonal.lean#L64-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/MetricDisjointSupportOrthogonal.lean#L64-L124

import Definitions.hex_ba.hex_c2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeRamifiedInducedPrimeField
import Definitions.hex_4e.hex_7a.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_MetricDisjointSupportOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Forms NumberField Classical
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.metric_disjoint_support_orthogonal (Tf : FormsTied D u) : MetricOrthogonalClasses D u := by sorry
