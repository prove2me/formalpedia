-- Prove2me | Theorems.hex_c8.hex_59.Thm_GlobalTheory_DefiniteAniso_eq_zero_of_hasSig
-- name    : GlobalTheory.DefiniteAniso.eq_zero_of_hasSig
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:48:42.93242+00:00
-- url     : https://prove2.me/theorems/c8598859-f9eb-5509-aabf-c748d1437eda
-- title:
--   Definite Aniso: eq zero of has Sig
-- statement:
--   The Definite Aniso construction uses the eq zero of has Sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicOfDefinite.lean#L34-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicOfDefinite.lean#L34-L51

import Mathlib
import Definitions.hex_a0.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsRationalDblCoord_fc0d7e7d8715338f
import Definitions.hex_92.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAdeleE
import Definitions.hex_5d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicOfDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cont
open GlobalTheory GlobalTheory.DefiniteAniso

theorem GlobalTheory.DefiniteAniso.eq_zero_of_hasSig {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : HasSig M n 0 ∨ HasSig M 0 n) (x : Fin n → ℂ)
    (hx : x ⬝ᵥ M *ᵥ star x = 0) : x = 0 := by sorry
