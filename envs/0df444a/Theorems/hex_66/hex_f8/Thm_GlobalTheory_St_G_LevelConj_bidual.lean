-- Prove2me | Theorems.hex_66.hex_f8.Thm_GlobalTheory_St_G_LevelConj_bidual
-- name    : GlobalTheory.St.G.LevelConj.bidual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:17:15.927287+00:00
-- url     : https://prove2.me/theorems/66f89808-b031-533c-9e20-6b2c8c73f9d7
-- title:
--   Level Conj: bidual
-- statement:
--   The Level Conj construction uses the bidual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLocalUnitaryLatticesOfLevel.lean#L37-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLocalUnitaryLatticesOfLevel.lean#L37-L54

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_a0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponents
import Definitions.hex_70.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterizationStatement
import Definitions.hex_07.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGLConjLatticePairsCovByDvrStatement
import Definitions.hex_03.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitCompletelyPlaceStructure
import Definitions.hex_a7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLevelLocalDualQuotientLengthOneStatement
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualOfDualFrames
import Definitions.hex_53.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalUnitaryLatticesOfLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.LevelConj
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {n : ℕ}

theorem GlobalTheory.St.G.LevelConj.bidual (B : LinearMap.BilinForm K (Fin n → K)) (hB : B.Nondegenerate)
    (N : Submodule O (Fin n → K)) (hfg : N.FG) (hsp : Submodule.span K (N : Set (Fin n → K)) = ⊤)
    (u : Fin n → K)
    (hu : ∀ w, (∀ u' ∈ N, B u' w ∈ (1 : Submodule O K)) → B u w ∈ (1 : Submodule O K)) : u ∈ N := by sorry
