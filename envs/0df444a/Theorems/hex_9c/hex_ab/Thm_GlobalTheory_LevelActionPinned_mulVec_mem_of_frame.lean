-- Prove2me | Theorems.hex_9c.hex_ab.Thm_GlobalTheory_LevelActionPinned_mulVec_mem_of_frame
-- name    : GlobalTheory.LevelActionPinned.mulVec_mem_of_frame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:17:57.147809+00:00
-- url     : https://prove2.me/theorems/9cab2917-e04e-5f15-8a54-9b5dfa2f6b6c
-- title:
--   Level Action Pinned: mul Vec mem of frame
-- statement:
--   The Level Action Pinned construction uses the mul Vec mem of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MulVecMemOfFrame.lean#L34-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MulVecMemOfFrame.lean#L34-L53

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_b2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevOfLiftsOfEqOne
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_9c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingSecond
import Definitions.hex_5d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.LevelActionPinned
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
  Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (e : A ≃+* B) (S : Subring B) (β : GL (Fin n) B)
  {P Q : AddSubgroup (Fin n → A)} {𝔞 : Set A}

theorem GlobalTheory.LevelActionPinned.mulVec_mem_of_frame (hP : ∀ z, z ∈ P ↔ ∀ i, ((β⁻¹).val *ᵥ fun i => e (z i)) i ∈ S)
    (hQ : Q = AddSubgroup.closure {w | ∃ a ∈ 𝔞, ∃ z ∈ P, w = a • z}) (m : Matrix (Fin n) (Fin n) A)
    (T : Matrix (Fin n) (Fin n) S) (hm : m.map e = β.val * T.map S.subtype * (β⁻¹).val) :
    ∀ z ∈ Q, m *ᵥ z ∈ Q := by sorry
