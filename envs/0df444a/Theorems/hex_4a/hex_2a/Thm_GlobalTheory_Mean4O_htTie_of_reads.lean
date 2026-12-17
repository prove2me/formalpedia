-- Prove2me | Theorems.hex_4a.hex_2a.Thm_GlobalTheory_Mean4O_htTie_of_reads
-- name    : GlobalTheory.Mean4O.htTie_of_reads
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:22:56.329078+00:00
-- url     : https://prove2.me/theorems/4a2a7bcb-4559-5e82-8971-e97554dd1a36
-- title:
--   Mean4 O: ht Tie of reads
-- statement:
--   The Mean4 O construction uses the ht Tie of reads property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedBasePt.lean#L36-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedBasePt.lean#L36-L72

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_7c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMetricFinitelyManyPlacesStatement
import Definitions.hex_07.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootMetricFinitelyManyPlacesStatement
import Definitions.hex_9d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightDecompositionClosedPointStatement
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointBelowAlgebraicStatement
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightAverageOverLiftsStatement
import Definitions.hex_7b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChangeStatement
import Definitions.hex_ed.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedBasePt
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TrueGeo_ExtConj_pts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O

theorem GlobalTheory.Mean4O.htTie_of_reads : ∀ (D : D7) (O : Setup D) (A : SlopeTestRemainingChoices O.Y) (T : Real0 O.Y) (H : Ht O.Y) (h : O.Reads A T H),
    O.MbIs → HtTie A H h.pts := by sorry
