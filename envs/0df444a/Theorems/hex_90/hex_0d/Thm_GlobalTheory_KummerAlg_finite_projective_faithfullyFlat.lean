-- Prove2me | Theorems.hex_90.hex_0d.Thm_GlobalTheory_KummerAlg_finite_projective_faithfullyFlat
-- name    : GlobalTheory.KummerAlg.finite_projective_faithfullyFlat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:30:09.571999+00:00
-- url     : https://prove2.me/theorems/900df373-fb95-40a1-944b-861b6d842c14
-- title:
--   Kummer Alg: finite projective faithfully Flat
-- statement:
--   The Kummer Alg construction uses the finite projective faithfully Flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraFiniteProjectiveFaithfullyFlat.lean#L203-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraFiniteProjectiveFaithfullyFlat.lean#L203-L241

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_39.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraFiniteProjectiveFaithfullyFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KummerAlg

theorem GlobalTheory.KummerAlg.finite_projective_faithfullyFlat : ∀ (B : Type) [CommRing B] (L : Type) [AddCommGroup L]
    [Module B L] [Module.Invertible B L] (q : ℕ) (φ : MultilinearMap B (fun _ : Fin q => L) B),
    0 < q → (∀ p : Ideal B, p.IsPrime → ∃ e : L, φ (fun _ => e) ∉ p) →
    Module.Finite B (GlobalTheory.KummerAlg.Alg φ) ∧ Module.Projective B (GlobalTheory.KummerAlg.Alg φ) ∧
      Module.FaithfullyFlat B (GlobalTheory.KummerAlg.Alg φ) := by sorry
