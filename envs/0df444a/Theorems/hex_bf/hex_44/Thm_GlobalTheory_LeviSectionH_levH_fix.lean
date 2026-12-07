-- Prove2me | Theorems.hex_bf.hex_44.Thm_GlobalTheory_LeviSectionH_levH_fix
-- name    : GlobalTheory.LeviSectionH.levH_fix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:25:16.515748+00:00
-- url     : https://prove2.me/theorems/bf44940f-3130-58ee-9bcf-0a4aa5bc403b
-- title:
--   Levi Section H: lev H fix
-- statement:
--   The Levi Section H construction uses the lev H fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingLocalClosed.lean#L85-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingLocalClosed.lean#L85-L94

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_b3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalClosed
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
noncomputable section
open GlobalTheory GlobalTheory.LeviSectionH
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
variable (c : R →+* R) (J : Matrix (Fin n) (Fin n) R)
variable {c J}
variable {x y : Fin n → R}

theorem GlobalTheory.LeviSectionH.levH_fix {m : ℕ} (ι : Matrix (Fin n) (Fin m) R)
    (h : ∀ j, (fun i => ι i j) ⬝ᵥ J *ᵥ cv c x = 0 ∧ (fun i => ι i j) ⬝ᵥ J *ᵥ cv c y = 0) (s r : R) :
    levH c J x y s r * ι = ι := by sorry
