-- Prove2me | Theorems.hex_97.hex_95.Thm_ModelDimension_Near_spMap_inj
-- name    : ModelDimension.Near.spMap_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:24:19.839129+00:00
-- url     : https://prove2.me/theorems/97959832-ddf4-4627-b146-e32084e4475d
-- title:
--   Near: sp Map inj
-- statement:
--   The Near construction uses the sp Map inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/DualMapRComp.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/DualMapRComp.lean#L13-L14

import Mathlib
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_61.hex_29.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_DualMapRComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)

theorem ModelDimension.Near.spMap_inj {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : spMap f = spMap g) : f = g := by sorry
