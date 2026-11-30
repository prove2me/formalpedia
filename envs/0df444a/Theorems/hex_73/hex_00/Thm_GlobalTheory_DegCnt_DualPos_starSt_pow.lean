-- Prove2me | Theorems.hex_73.hex_00.Thm_GlobalTheory_DegCnt_DualPos_starSt_pow
-- name    : GlobalTheory.DegCnt.DualPos.starSt_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:45:50.188531+00:00
-- url     : https://prove2.me/theorems/730063e7-3545-5978-a5ce-57c20efa748a
-- title:
--   Dual Pos: star St pow
-- statement:
--   The Dual Pos construction uses the star St pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermFramePairSplitTermNearReferenceBySkew.lean#L52-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermFramePairSplitTermNearReferenceBySkew.lean#L52-L64

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_b0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModulesStatement
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairSplitTermNearReferenceBySkew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.DualPos
variable {R K V : Type} [CommRing R] [Field K] [StarRing K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V]

theorem GlobalTheory.DegCnt.DualPos.starSt_pow {c : Ideal R} (h1 : StarSt K (⊤ : Ideal R)) (hc : StarSt K c) (n : ℕ) : StarSt K (c ^ n) := by sorry
