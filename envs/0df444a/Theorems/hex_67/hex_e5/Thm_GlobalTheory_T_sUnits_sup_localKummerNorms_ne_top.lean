-- Prove2me | Theorems.hex_67.hex_e5.Thm_GlobalTheory_T_sUnits_sup_localKummerNorms_ne_top
-- name    : GlobalTheory.T.sUnits_sup_localKummerNorms_ne_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:15:45.330891+00:00
-- url     : https://prove2.me/theorems/67e5f237-34d2-502f-af9c-7dba82b278c9
-- title:
--   T: s Units sup local Kummer Norms ne top
-- statement:
--   The T construction uses the s Units sup local Kummer Norms ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/SUnitsSupLocalKummerNormsNeTopStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/SUnitsSupLocalKummerNormsNeTopStatement.lean#L7-L8

import Mathlib
import Definitions.hex_96.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsSupLocalKummerNormsNeTop
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_c8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsSupLocalKummerNormsNeTopStatement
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

theorem GlobalTheory.T.sUnits_sup_localKummerNorms_ne_top : ∀ (p : ℕ) (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] (ζ : F) (δ : Fˣ) (S : Finset (HeightOneSpectrum (𝓞 F))), p.Prime → IsPrimitiveRoot ζ p → AdmP p F S → δ ∈ sUnits F S → (∀ r : F, r ^ p ≠ (δ : F)) → sUnits F S ⊔ finNorm p F δ S ≠ ⊤ := by sorry
