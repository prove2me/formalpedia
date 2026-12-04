-- Prove2me | Theorems.hex_51.hex_af.Thm_GlobalTheory_LiftCentral_heis_map
-- name    : GlobalTheory.LiftCentral.heis_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:24:28.195365+00:00
-- url     : https://prove2.me/theorems/51af7b99-e190-5f1d-85fd-8fd94d7b1f32
-- title:
--   Lift Central: heis map
-- statement:
--   The Lift Central construction uses the heis map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHeisenbergCenterExists.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHeisenbergCenterExists.lean#L123-L125

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_f1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHeisenbergCenterExists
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
open GlobalTheory GlobalTheory.LiftCentral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LiftCentral.heis_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ} (a w : Fin m → R) (α : R) :
    (Heisenberg₂ a w α).map φ = Heisenberg₂ (fun k => φ (a k)) (fun k => φ (w k)) (φ α) := by sorry
