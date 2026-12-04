-- Prove2me | Theorems.hex_58.hex_5f.Thm_GlobalTheory_LiftHeisW_heis_map
-- name    : GlobalTheory.LiftHeisW.heis_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:34:03.518862+00:00
-- url     : https://prove2.me/theorems/585f615c-f531-5530-b60c-5c89358263e9
-- title:
--   Lift Heis W: heis map
-- statement:
--   The Lift Heis W construction uses the heis map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHeisenbergTranslateExists.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHeisenbergTranslateExists.lean#L56-L59

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasisGramEqStatement
import Definitions.hex_e0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetAdaptedBasisStatement
import Definitions.hex_2c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHeisenbergTranslateExists
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.LiftHeisW
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.LiftHeisW.heis_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ} (a w : Fin m → R) (α : R) :
    (Heisenberg₂ a w α).map f = Heisenberg₂ (fun k => f (a k)) (fun k => f (w k)) (f α) := by sorry
