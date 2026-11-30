-- Prove2me | Theorems.hex_9b.hex_dd.Thm_GlobalTheory_TypeInertia_twGL_one_chi
-- name    : GlobalTheory.TypeInertia.twGL_one_chi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:11:12.53072+00:00
-- url     : https://prove2.me/theorems/9bdd1c74-5711-5763-8e28-328b6cb529af
-- title:
--   Type Inertia: tw GL one chi
-- statement:
--   The Type Inertia construction uses the tw GL one chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyZeroOfDeRhamCharacter.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyZeroOfDeRhamCharacter.lean#L49-L53

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyZeroOfDeRhamCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open Formalism.MainNotions.PairedCharacterCondition Polynomial
open Classical
noncomputable section
open GlobalTheory GlobalTheory.TypeInertia
variable {D : D7}

theorem GlobalTheory.TypeInertia.twGL_one_chi {k : Type} [Field k] {Γ : Type} [Group Γ] (χ : Γ →* GL (Fin 1) k) :
    SumRepresentations.At.twGL (1 : Γ →* GL (Fin 1) k) (Matrix.GeneralLinearGroup.det.comp χ) = χ := by sorry
