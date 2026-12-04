-- Prove2me | Theorems.hex_a8.hex_e7.Thm_GlobalTheory_PDivGroup_IdemSplit_exists_of_family
-- name    : GlobalTheory.PDivGroup.IdemSplit.exists_of_family
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:46:30.255585+00:00
-- url     : https://prove2.me/theorems/a8e737de-d4b0-52ee-a32d-e298daaee801
-- title:
--   Idem Split: exists of family
-- statement:
--   The Idem Split construction uses the exists of family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRangeBaseChangeOfIdem.lean#L56-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRangeBaseChangeOfIdem.lean#L56-L102

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_ae.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHopfIdealKerIdealOfBialgHom
import Definitions.hex_91.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAppEqBialgHomKernelIdealOfIdempotents
import Definitions.hex_3f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerIdealFinrankEqPowOfIdempotent
import Definitions.hex_08.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCocommOfSurjective
import Definitions.hex_ad.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorClosedImmersion
import Definitions.hex_db.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeBaseChangeOfIdem
import Theorems.hex_6b.hex_56.Thm_GlobalTheory_PDivGroup_KerGrp_exists_of_family

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct Coalgebra Bialgebra GlobalTheory.PDiv
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PDivGroup GlobalTheory.PDivGroup.IdemSplit
open GlobalTheory.PDivGroup.KerGrp

theorem GlobalTheory.PDivGroup.IdemSplit.exists_of_family {p : ℕ} {k : Type} [CommRing k] (G : PDivGroup p k)
    (v : G ⟶ G) (h₀ : ℕ) (B : ℕ → Type) [∀ n, CommRing (B n)] [∀ n, HopfAlgebra k (B n)]
    [∀ n, Module.Projective k (B n)]
    (π : ∀ n, G.A n →ₐc[k] B n) (hπ : ∀ n, Function.Surjective (π n))
    (hk : ∀ n, RingHom.ker (π n) = kerIdeal (v.app n))
    (h : ∀ (n : ℕ) (q : PrimeSpectrum k), Module.rankAtStalk (B n) q = p ^ (n * h₀)) :
    ∃ (K : PDivGroup p k) (i : K ⟶ G), ∀ n : ℕ, Function.Surjective (i.app n) ∧
      RingHom.ker (i.app n) = kerIdeal (v.app n) := by sorry
