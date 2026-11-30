-- Prove2me | Theorems.hex_b9.hex_5d.Thm_GlobalTheory_SupPowNorm_exists_prime_dvd_card
-- name    : GlobalTheory.SupPowNorm.exists_prime_dvd_card
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:12:55.459679+00:00
-- url     : https://prove2.me/theorems/b95ddbe4-687e-59a3-a765-72b2a1ff1493
-- title:
--   Sup Pow Norm: exists prime dvd card
-- statement:
--   The Sup Pow Norm construction uses the exists prime dvd card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMemOfListProdMem.lean#L163-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMemOfListProdMem.lean#L163-L172

import Mathlib
import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmulMemSpanIntegers
import Definitions.hex_12.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemOfListProdMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.SupPowNorm
open Formalism.IndefR.Arith
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.SupPowNorm.exists_prime_dvd_card (P : HeightOneSpectrum (𝓞 E)) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 E) ∈ P.asIdeal ∧ p ∣ Nat.card (𝓞 E ⧸ P.asIdeal) := by sorry
