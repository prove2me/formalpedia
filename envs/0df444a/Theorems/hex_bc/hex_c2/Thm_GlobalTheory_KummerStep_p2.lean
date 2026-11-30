-- Prove2me | Theorems.hex_bc.hex_c2.Thm_GlobalTheory_KummerStep_p2
-- name    : GlobalTheory.KummerStep.p2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:01:03.968847+00:00
-- url     : https://prove2.me/theorems/bcc2a366-0ca3-4d8e-b3da-993c81003745
-- title:
--   Kummer Step: p2
-- statement:
--   The Kummer Step construction uses the p2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicardTorsionTrivialOfTorsorsHaveSections.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicardTorsionTrivialOfTorsorsHaveSections.lean#L15-L15

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_e2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraFiniteProjectiveFaithfullyFlatStatement
import Definitions.hex_16.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijectiveStatement
import Definitions.hex_63.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMultilinearFormOfPicTorsionStatement
import Definitions.hex_27.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicardTorsionTrivialOfTorsorsHaveSections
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
open GlobalTheory GlobalTheory.KummerStep
open GlobalTheory.KummerAlg

theorem GlobalTheory.KummerStep.p2 : ∀ (B : Type) [CommRing B] (L : Type) [AddCommGroup L] [Module B L] [Module.Invertible B L] (q : ℕ) [NeZero q] (φ : MultilinearMap B (fun _ : Fin q => L) B), IsUnit (q : B) → (∀ p : Ideal B, p.IsPrime → ∃ e : L, φ (fun _ => e) ∉ p) → ∀ (ζ : B) (hζ : ζ ^ q = 1), (∀ k : ℕ, 0 < k → k < q → IsUnit (1 - ζ ^ k)) → Function.Bijective (Algebra.TensorProduct.productMap (Pi.algHom B (fun _ : Multiplicative (ZMod q) => GlobalTheory.KummerAlg.Alg φ) (fun _ => AlgHom.id B (GlobalTheory.KummerAlg.Alg φ))) (Pi.algHom B (fun _ : Multiplicative (ZMod q) => GlobalTheory.KummerAlg.Alg φ) (fun g => (GlobalTheory.KummerAlg.act φ ζ hζ g).toAlgHom))) := by sorry
