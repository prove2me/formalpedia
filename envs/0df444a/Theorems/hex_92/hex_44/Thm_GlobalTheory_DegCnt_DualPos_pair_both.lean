-- Prove2me | Theorems.hex_92.hex_44.Thm_GlobalTheory_DegCnt_DualPos_pair_both
-- name    : GlobalTheory.DegCnt.DualPos.pair_both
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:46:02.740835+00:00
-- url     : https://prove2.me/theorems/9244e570-2a6b-52c7-b08c-8fe90688a14e
-- title:
--   Dual Pos: pair both
-- statement:
--   The Dual Pos construction uses the pair both property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermFramePairSplitTermNearReferenceBySkew.lean#L90-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermFramePairSplitTermNearReferenceBySkew.lean#L90-L97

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

theorem GlobalTheory.DegCnt.DualPos.pair_both (H : HermSpace K V) {c : Ideal R} (h1 : StarSt K (⊤ : Ideal R)) (hc : StarSt K c)
    {M : Submodule R V} {n m k : ℕ} {v w : V}
    (hv : v ∈ Bd (c ^ n) M) (hw : w ∈ Bd (c ^ m) M)
    (h : ∀ x ∈ M, ∀ y ∈ M, H.B x y ∈ Bd (c ^ k) (1 : Submodule R K)) :
    H.B v w ∈ Bd (c ^ (n + (m + k))) (1 : Submodule R K) := by sorry
