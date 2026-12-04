-- Prove2me | Theorems.hex_6f.hex_70.Thm_GlobalTheory_DefiniteAniso_eq_zero_of_congr_one
-- name    : GlobalTheory.DefiniteAniso.eq_zero_of_congr_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:33:14.331691+00:00
-- url     : https://prove2.me/theorems/6f708812-f8af-59f8-9c6a-16e49b44d146
-- title:
--   Definite Aniso: eq zero of congr one
-- statement:
--   The Definite Aniso construction uses the eq zero of congr one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicOfDefinite.lean#L10-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicOfDefinite.lean#L10-L32

import Mathlib
import Definitions.hex_a0.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsRationalDblCoord_fc0d7e7d8715338f
import Definitions.hex_92.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAdeleE
import Definitions.hex_5d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicOfDefinite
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cont
open GlobalTheory GlobalTheory.DefiniteAniso

theorem GlobalTheory.DefiniteAniso.eq_zero_of_congr_one {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin n)
    {M : Matrix (Fin n) (Fin n) ℂ} {A : Matrix (Fin n) ι ℂ} (h1 : Aᵀ * M * A.map star = 1) (x : Fin n → ℂ)
    (hx : x ⬝ᵥ M *ᵥ star x = 0) : x = 0 := by sorry
