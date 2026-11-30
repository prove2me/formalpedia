-- Prove2me | Theorems.hex_b3.hex_6a.Thm_GlobalTheory_TypeInertia_inePol_char
-- name    : GlobalTheory.TypeInertia.inePol_char
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:11:00.652847+00:00
-- url     : https://prove2.me/theorems/b36ae66d-2a1a-50b8-9bdd-23915160374a
-- title:
--   Type Inertia: ine Pol char
-- statement:
--   The Type Inertia construction uses the ine Pol char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyZeroOfDeRhamCharacter.lean#L210-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyZeroOfDeRhamCharacter.lean#L210-L219

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyZeroOfDeRhamCharacter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.TypeInertia.inePol_char (P : Pend D) (k : Fin 2) (w : HeightOneSpectrum (𝓞 D.host.E))
    (hwk : w ∈ placesOver D.host.E (D.host.g k)) (L : D.naut.LP w) (a : ZMod (D.host.g k))
    (hlab : D.naut.items₂ k w L = X - C a) (hdim : D.naut.lpDim L = 1) :
    haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    ∀ σ ∈ Ine (F := D.host.E) (D.nd.plOm.1 w),
      D.naut.inePol L σ = X - C (P.om k w (algebraMap (ZMod (D.host.g k)) (Formalism.CyclotomicNorms.Fbar (D.host.g k)) a) σ) := by sorry
