-- Prove2me | Theorems.hex_6a.hex_1f.Thm_GroundTheory_Global_Quadratic_torsionOrder_eq_two_of_nrRealPlaces_pos
-- name    : GroundTheory.Global.Quadratic.torsionOrder_eq_two_of_nrRealPlaces_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:57:22.394324+00:00
-- url     : https://prove2.me/theorems/6a1f429e-0fc3-5d96-adac-aca4b5c6cb1c
-- title:
--   Quadratic: torsion Order eq two of nr Real Places pos
-- statement:
--   The Quadratic construction uses the torsion Order eq two of nr Real Places pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/Quadratic.lean#L237-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/Quadratic.lean#L237-L252

import Mathlib
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
import Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular
import Definitions.hex_56.hex_9c.Def_GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Filter Topology Complex NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
set_option backward.isDefEq.respectTransparency false

theorem GroundTheory.Global.Quadratic.torsionOrder_eq_two_of_nrRealPlaces_pos {F : Type*} [Field F] [NumberField F]
    (h : 0 < nrRealPlaces F) : torsionOrder F = 2 := by sorry
