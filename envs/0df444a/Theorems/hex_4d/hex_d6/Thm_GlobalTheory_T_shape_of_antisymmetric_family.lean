-- Prove2me | Theorems.hex_4d.hex_d6.Thm_GlobalTheory_T_shape_of_antisymmetric_family
-- name    : GlobalTheory.T.shape_of_antisymmetric_family
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:09:06.343812+00:00
-- url     : https://prove2.me/theorems/4dd63bce-a2e1-5e28-b746-77fa5e522ba3
-- title:
--   T: shape of antisymmetric family
-- statement:
--   The T construction uses the shape of antisymmetric family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShapeOfAntisymmetricFamilyStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShapeOfAntisymmetricFamilyStatement.lean#L8-L9

import Mathlib
import Definitions.hex_db.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeOfAntisymmetricFamily
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_8b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeOfAntisymmetricFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.shape_of_antisymmetric_family : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (Φ : ℝ → Fn Y) (hh : Fn Y), 0 < Y.vol → Antisym Φ hh → FlagHt D.what₂.Tau Y.N hh → WallBd Φ → ShapeT Φ hh := by sorry
