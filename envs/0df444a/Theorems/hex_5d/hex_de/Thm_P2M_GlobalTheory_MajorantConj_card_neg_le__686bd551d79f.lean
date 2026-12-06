-- Prove2me | Theorems.hex_5d.hex_de.Thm_P2M_GlobalTheory_MajorantConj_card_neg_le__686bd551d79f
-- name    : P2M_GlobalTheory_MajorantConj_card_neg_le__686bd551d79f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:22:28.609895+00:00
-- url     : https://prove2.me/theorems/5dde77ba-5284-5b1b-9066-5d9ea6e78a5e
-- title:
--   P2 M Global Theory Majorant Conj card neg le  686bd551d79f: P2 M Global Theory Majorant Conj card neg le  686bd551d79f
-- statement:
--   The P2 M Global Theory Majorant Conj card neg le  686bd551d79f construction uses the P2 M Global Theory Majorant Conj card neg le  686bd551d79f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ArchimedeanMajorantStabilisersConjugate.lean#L120-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ArchimedeanMajorantStabilisersConjugate.lean#L120-L136

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_72.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ArchimedeanMajorantStabilisersConjugate
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MajorantConj
open scoped Matrix
variable {A : Type} [CommRing A] (s : A →+* A) {n : ℕ}

theorem P2M_GlobalTheory_MajorantConj_card_neg_le__686bd551d79f (φ : A →+* ℂ) (hφ : ∀ y, starRingEnd ℂ (φ y) = φ (s y)) (ε ε' : Fin n → Bool)
    (M : Matrix (Fin n) (Fin n) A) (h : Formalism.UG.cT s M * sgnDiag A ε * M = sgnDiag A ε') :
    Fintype.card {i // ε' i = false} ≤ Fintype.card {i // ε i = false} := by sorry

alias «GlobalTheory».«MajorantConj».«card_neg_le'» := P2M_GlobalTheory_MajorantConj_card_neg_le__686bd551d79f
