-- Prove2me | Theorems.hex_d0.hex_c6.Thm_GlobalTheory_UnipRed_eq_one_of_unipotent_reduction
-- name    : GlobalTheory.UnipRed.eq_one_of_unipotent_reduction
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:46:11.286591+00:00
-- url     : https://prove2.me/theorems/d0c6807c-0a57-5664-8c74-f9fa3f5b7585
-- title:
--   Unip Red: eq one of unipotent reduction
-- statement:
--   The Unip Red construction uses the eq one of unipotent reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqOneOfFiniteOrderUnipotentReductionLargePrime.lean#L58-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqOneOfFiniteOrderUnipotentReductionLargePrime.lean#L58-L80

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_df.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlEqOneOfPowPrimePow
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfFiniteOrderUnipotentReductionLargePrime
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipRed

theorem GlobalTheory.UnipRed.eq_one_of_unipotent_reduction :
    ∀ (E R k : Type) [Field E] [NumberField E] [CommRing R] [CommRing k] (S : Subring R) (ι : E →+* R) (φ : S →+* k) (p n : ℕ), p.Prime → CharP k p → Module.finrank ℚ E * n + 1 < p → ∀ (u : GL (Fin n) E) (x : GL (Fin n) R) (y : GL (Fin n) S), IsOfFinOrder u → Formalism.UG.bc S.subtype y = x⁻¹ * Formalism.UG.bc ι u * x → IsNilpotent ((Formalism.UG.bc φ y : GL (Fin n) k).val - 1) → u = 1 := by sorry
