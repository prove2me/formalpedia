-- Prove2me | Theorems.hex_b7.hex_fa.Thm_GlobalTheory_SelDetLength_trep_apply
-- name    : GlobalTheory.SelDetLength.trep_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:14:42.358131+00:00
-- url     : https://prove2.me/theorems/b7faf9e7-578f-5873-91e4-e257ab398eac
-- title:
--   Sel Det Length: trep apply
-- statement:
--   The Sel Det Length construction uses the trep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistedSelmerLengthsEqDeterminantValuation.lean#L173-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistedSelmerLengthsEqDeterminantValuation.lean#L173-L176

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_2f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthKerMatActKmodEqAddValDet
import Definitions.hex_af.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RestrictionH1MemBlochKato
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedSelmerLengthsEqDeterminantValuation
import Theorems.hex_ad.hex_d1.Thm_GlobalTheory_BKIntegralToRational_trep_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.SelDetLength
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i) (k : ℕ)
variable (ψ : GE N →* (X.Ok i k)ˣ)

theorem GlobalTheory.SelDetLength.trep_apply (g : GE N) (x : Fin D.R.r → KmodO (X.Ok i k)) (a : Fin D.R.r) :
    Trep i s k ψ g x a = (((ψ g)⁻¹ : (X.Ok i k)ˣ) : X.Ok i k) • ∑ b, phiK X i k
      (((Tgl i s g : GL (Fin D.R.r) (X.O0 i)) : Matrix (Fin D.R.r) (Fin D.R.r) _) a b) • x b := by sorry
