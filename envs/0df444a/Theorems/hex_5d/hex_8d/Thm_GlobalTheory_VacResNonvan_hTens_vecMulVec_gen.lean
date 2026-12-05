-- Prove2me | Theorems.hex_5d.hex_8d.Thm_GlobalTheory_VacResNonvan_hTens_vecMulVec_gen
-- name    : GlobalTheory.VacResNonvan.hTens_vecMulVec_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:49:44.020136+00:00
-- url     : https://prove2.me/theorems/5d8de974-1c68-5248-ac04-040076c96a2f
-- title:
--   Vac Res Nonvan: h Tens vec Mul Vec gen
-- statement:
--   The Vac Res Nonvan construction uses the h Tens vec Mul Vec gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCoordinateInjectionAdapted.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCoordinateInjectionAdapted.lean#L12-L20

import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_62.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCoordinateInjectionAdapted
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
open GlobalTheory GlobalTheory.VacResNonvan

theorem GlobalTheory.VacResNonvan.hTens_vecMulVec_gen {R E : Type} [CommRing R] [CommRing E] [Algebra R E] (c : E →ₐ[R] E)
    {α β : Type} [Fintype α] [Fintype β] (JA : Matrix α α E) (JB : Matrix β β E) (x x' : α → E) (y y' : β → E) :
    GlobalTheory.WeilM.hTens c JA JB (Matrix.vecMulVec x y) (Matrix.vecMulVec x' y') =
      (∑ i : α, ∑ k : α, x i * JA i k * c (x' k)) * (∑ j : β, ∑ l : β, y j * JB j l * c (y' l)) := by sorry
