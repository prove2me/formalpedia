-- Prove2me | Theorems.hex_bd.hex_27.Thm_GlobalTheory_T_lattice_comparison_on_points
-- name    : GlobalTheory.T.lattice_comparison_on_points
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:20:20.990545+00:00
-- url     : https://prove2.me/theorems/bd27258b-5be2-56dc-bcb8-cd202bc67efb
-- title:
--   T: lattice comparison on points
-- statement:
--   The T construction uses the lattice comparison on points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeComparisonOnPointsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeComparisonOnPointsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_08.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeComparisonOnPoints
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_92.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeComparisonOnPointsStatement
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TrueGeo_ExtConj_pts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lattice_comparison_on_points : Hypotheses2 → HypothesesH → OnObj fun _ _ _ _ H h => LatCmp H h.pts := by sorry
