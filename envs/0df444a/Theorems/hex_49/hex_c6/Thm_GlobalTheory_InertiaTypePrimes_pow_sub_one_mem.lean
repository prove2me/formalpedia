-- Prove2me | Theorems.hex_49.hex_c6.Thm_GlobalTheory_InertiaTypePrimes_pow_sub_one_mem
-- name    : GlobalTheory.InertiaTypePrimes.pow_sub_one_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:29:57.397302+00:00
-- url     : https://prove2.me/theorems/49c6b89e-44c0-53ff-b85d-740a47340f9d
-- title:
--   Inertia Type Primes: pow sub one mem
-- statement:
--   The Inertia Type Primes construction uses the pow sub one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaTypePrimesOfAdmissible.lean#L36-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaTypePrimesOfAdmissible.lean#L36-L53

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_c4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTypePrimesOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
open Formalism.MainNotions.N
open scoped Matrix Pointwise
open GlobalTheory GlobalTheory.InertiaTypePrimes
variable {Γ R : Type} [Group Γ] [CommRing R] {r : ℕ}

theorem GlobalTheory.InertiaTypePrimes.pow_sub_one_mem (I : Ideal R) (l m : ℕ) (hl : (l : R) ∈ I) (Y : Matrix (Fin r) (Fin r) R)
    (hY : ∀ a b, (Y - 1) a b ∈ I ^ (m + 1)) (a b : Fin r) : (Y ^ l - 1) a b ∈ I ^ (m + 2) := by sorry
