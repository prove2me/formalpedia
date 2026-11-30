-- Prove2me | Theorems.hex_b0.hex_83.Thm_P2M_CrystallineSemistableComparison_thick_eqToHom___f876d799cdbf
-- name    : P2M_CrystallineSemistableComparison_thick_eqToHom___f876d799cdbf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:12:50.277262+00:00
-- url     : https://prove2.me/theorems/b083dd3d-f012-5ed8-a6ff-98e070b87d61
-- title:
--   P2 M Crystalline Semistable Comparison thick eq To Hom   f876d799cdbf: P2 M Crystalline Semistable Comparison thick eq To Hom   f876d799cdbf
-- statement:
--   The P2 M Crystalline Semistable Comparison thick eq To Hom   f876d799cdbf construction uses the P2 M Crystalline Semistable Comparison thick eq To Hom   f876d799cdbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/PullRId.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/PullRId.lean#L30-L33

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory.LogCris
open CrystallineSemistableComparison

theorem P2M_CrystallineSemistableComparison_thick_eqToHom___f876d799cdbf {b : Base} {L : b.Fun} {A T : Thick L} (e : A = T) :
    HEq (eqToHom e).φ (RingHom.id T.B) := by sorry

alias «CrystallineSemistableComparison».«thick_eqToHom_φ» := P2M_CrystallineSemistableComparison_thick_eqToHom___f876d799cdbf
