-- Prove2me | Theorems.hex_4d.hex_eb.Thm_P2M_GlobalTheory_T_exists_place_pow_and_not_pow__a87cd1a79ed8
-- name    : P2M_GlobalTheory_T_exists_place_pow_and_not_pow__a87cd1a79ed8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:09:38.865343+00:00
-- url     : https://prove2.me/theorems/4deb4d4e-d928-40da-87bf-fad0fde39eea
-- title:
--   P2 M Global Theory T exists place pow and not pow  a87cd1a79ed8: P2 M Global Theory T exists place pow and not pow  a87cd1a79ed8
-- statement:
--   The P2 M Global Theory T exists place pow and not pow  a87cd1a79ed8 construction uses the P2 M Global Theory T exists place pow and not pow  a87cd1a79ed8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsPlacePowAndNotPowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsPlacePowAndNotPowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPlacePowAndNotPow
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_a9.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPlacePowAndNotPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_place_pow_and_not_pow__a87cd1a79ed8 : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] (ζ δ u : F) (S₀ : Finset (HeightOneSpectrum (𝓞 F))), p.Prime → IsPrimitiveRoot ζ p → δ ≠ 0 → u ≠ 0 → (∀ r : F, r ^ p ≠ δ) → (∀ (k : ℕ) (r : F), u ≠ δ ^ k * r ^ p) → ∃ v, v ∉ S₀ ∧ (∃ r : v.adicCompletion F, r ^ p = algebraMap F (v.adicCompletion F) δ) ∧ ∀ r : v.adicCompletion F, r ^ p ≠ algebraMap F (v.adicCompletion F) u := by sorry

alias «GlobalTheory».«T».«exists_place_pow_and_not_pow'» := P2M_GlobalTheory_T_exists_place_pow_and_not_pow__a87cd1a79ed8
