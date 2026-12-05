-- Prove2me | Theorems.hex_c3.hex_41.Thm_P2M_GlobalTheory_LatPlaneSplit_mulVec_vecMulVec__150d6b0b532b
-- name    : P2M_GlobalTheory_LatPlaneSplit_mulVec_vecMulVec__150d6b0b532b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:42:59.177583+00:00
-- url     : https://prove2.me/theorems/c3416be6-65ef-59d3-bf26-b5a9ff007e47
-- title:
--   P2 M Global Theory Lat Plane Split mul Vec vec Mul Vec  150d6b0b532b: P2 M Global Theory Lat Plane Split mul Vec vec Mul Vec  150d6b0b532b
-- statement:
--   The P2 M Global Theory Lat Plane Split mul Vec vec Mul Vec  150d6b0b532b construction uses the P2 M Global Theory Lat Plane Split mul Vec vec Mul Vec  150d6b0b532b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeElementDecompositionAlongPlane.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeElementDecompositionAlongPlane.lean#L40-L43

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_aa.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeElementDecompositionAlongPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.LatPlaneSplit

theorem P2M_GlobalTheory_LatPlaneSplit_mulVec_vecMulVec__150d6b0b532b {R : Type} [CommRing R] {m k l : ℕ} (A : Matrix (Fin m) (Fin l) R) (u : Fin l → R)
    (y : Fin k → R) : Matrix.vecMulVec (A *ᵥ u) y = A * Matrix.vecMulVec u y := by sorry

alias «GlobalTheory».«LatPlaneSplit».«mulVec_vecMulVec'» := P2M_GlobalTheory_LatPlaneSplit_mulVec_vecMulVec__150d6b0b532b
