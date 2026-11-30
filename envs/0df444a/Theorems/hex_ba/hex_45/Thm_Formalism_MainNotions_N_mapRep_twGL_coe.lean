-- Prove2me | Theorems.hex_ba.hex_45.Thm_Formalism_MainNotions_N_mapRep_twGL_coe
-- name    : Formalism.MainNotions.N.mapRep_twGL_coe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:16:11.087024+00:00
-- url     : https://prove2.me/theorems/ba45f08b-ce56-4dee-bc38-c7eb367fa03a
-- title:
--   N: map Rep tw GL coe
-- statement:
--   The N construction uses the map Rep tw GL coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ResidualIrreducibleOfTheorem.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ResidualIrreducibleOfTheorem.lean#L21-L28

import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_da.hex_20.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleOfTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain

theorem Formalism.MainNotions.N.mapRep_twGL_coe {Γ : Type} [Group Γ] {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (f : A →+* B)
    (ρ : Γ →* GL (Fin n) A) (ξ : Γ →* Aˣ) (g : Γ) :
    ((mapRep f (Formalism.MainNotions.SumRepresentations.At.twGL ρ ξ) g : GL _ _) : Matrix (Fin n) (Fin n) B) =
      f ((ξ g : Aˣ) : A) • ((mapRep f ρ g : GL _ _) : Matrix (Fin n) (Fin n) B) := by sorry
