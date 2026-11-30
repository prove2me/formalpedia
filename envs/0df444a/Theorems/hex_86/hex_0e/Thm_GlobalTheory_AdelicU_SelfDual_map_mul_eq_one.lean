-- Prove2me | Theorems.hex_86.hex_0e.Thm_GlobalTheory_AdelicU_SelfDual_map_mul_eq_one
-- name    : GlobalTheory.AdelicU.SelfDual.map_mul_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:51:15.301485+00:00
-- url     : https://prove2.me/theorems/860e5d5d-a780-5c7e-ac4f-a1994ff2efd5
-- title:
--   Self Dual: map mul eq one
-- statement:
--   The Self Dual construction uses the map mul eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L145-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L145-L147

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
omit [NumberField E]
variable {L : Submodule (𝓞 E) (Fin n → E)} {k : ℕ} {S : Matrix (Fin n) (Fin k) E} {Φ : Matrix (Fin k) (Fin n) E}
omit [NumberField F]

theorem GlobalTheory.AdelicU.SelfDual.map_mul_eq_one (R : Type) [CommRing R] [Algebra F R] (h1 : S * Φ = 1) :
    S.map (inclR (F := F) R) * Φ.map (inclR (F := F) R) = 1 := by sorry
