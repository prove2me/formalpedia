-- Prove2me | Theorems.hex_8d.hex_a9.Thm_GlobalTheory_LevelIndexCompare_det_eq_algebraMap_det
-- name    : GlobalTheory.LevelIndexCompare.det_eq_algebraMap_det
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:29:38.326796+00:00
-- url     : https://prove2.me/theorems/8da97eb7-8ff0-577f-bae3-c0957f9f3404
-- title:
--   Level Index Compare: det eq algebra Map det
-- statement:
--   The Level Index Compare construction uses the det eq algebra Map det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IndexAtLevelIffOuterClausesAnd.lean#L15-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IndexAtLevelIffOuterClausesAnd.lean#L15-L42

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelIndexCompare
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.IndexAtLevelRanks

theorem GlobalTheory.LevelIndexCompare.det_eq_algebraMap_det {R K A W : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [AddCommGroup A] [Module R A] [Module.Free R A] [Module.Finite R A]
    [AddCommGroup W] [Module K W] [Module R W] [IsScalarTower R K W]
    (j : A →ₗ[R] W) (hj : Function.Injective j) (hs : Submodule.span K (Set.range j) = ⊤)
    (G : W →ₗ[K] W) (G₀ : A →ₗ[R] A) (h : ∀ x, G (j x) = j (G₀ x)) :
    LinearMap.det G = algebraMap R K (LinearMap.det G₀) := by sorry
