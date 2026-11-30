-- Prove2me | Theorems.hex_cd.hex_fc.Thm_GlobalTheory_TypeInertia_potCrys_of
-- name    : GlobalTheory.TypeInertia.potCrys_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:11:10.453195+00:00
-- url     : https://prove2.me/theorems/cdfc86d2-4d4a-5150-b3ed-efbc689a4e12
-- title:
--   Type Inertia: pot Crys of
-- statement:
--   The Type Inertia construction uses the pot Crys of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyZeroOfDeRhamCharacter.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyZeroOfDeRhamCharacter.lean#L30-L38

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

theorem GlobalTheory.TypeInertia.potCrys_of (h0 : SumRepresentations.tie0 D) (hPH : tiePH (D := D)) (i : D.nd.Loc)
    (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) {a : ℕ}
    (ρ : GE D.nd →* GL (Fin a) (D.nd.O i))
    (hc : Continuous fun g => ((ρ g : GL (Fin a) (D.nd.O i)) : Matrix (Fin a) (Fin a) (D.nd.O i)))
    (hdR : D.naut.IsdRW i (mapRep (iotaOQ D.nd D.naut i) ρ) w)
    (hm : D.naut.mono0 (D.naut.wdOf i (mapRep (iotaOQ D.nd D.naut i) ρ) w)) :
    Br.IsPotCrysW D.loc D.nbr i w hw ρ := by sorry
