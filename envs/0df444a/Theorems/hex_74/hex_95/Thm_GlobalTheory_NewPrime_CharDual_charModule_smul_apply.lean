-- Prove2me | Theorems.hex_74.hex_95.Thm_GlobalTheory_NewPrime_CharDual_charModule_smul_apply
-- name    : GlobalTheory.NewPrime.CharDual.charModule_smul_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:55:04.213701+00:00
-- url     : https://prove2.me/theorems/749589a3-20a5-5ae4-838f-1833c5a1051f
-- title:
--   Char Dual: char Module smul apply
-- statement:
--   The Char Dual construction uses the char Module smul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PerfectPairingFiniteModuleRowsCriterion.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PerfectPairingFiniteModuleRowsCriterion.lean#L42-L44

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_9f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerfectPairingFiniteModuleRowsCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun
  GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.CharDual
variable (A : Type) [CommRing A] (n : ℕ)

theorem GlobalTheory.NewPrime.CharDual.charModule_smul_apply (a : A) (φ : A →+ ZMod n) (b : A) :
    (@HSMul.hSMul A (A →+ ZMod n) (A →+ ZMod n)
      (@instHSMul A (A →+ ZMod n) (charModule A n).toSMul) a φ) b = φ (a * b) := by sorry
