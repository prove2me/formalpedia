-- Prove2me | Theorems.hex_a2.hex_07.Thm_GlobalTheory_TypePlaceCover_isConjPl_conjPl
-- name    : GlobalTheory.TypePlaceCover.isConjPl_conjPl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:11:36.24352+00:00
-- url     : https://prove2.me/theorems/a2071b6c-6853-5c05-8eae-80e2ebb7eff2
-- title:
--   Type Place Cover: is Conj Pl conj Pl
-- statement:
--   The Type Place Cover construction uses the is Conj Pl conj Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjPlMemPlacesOver.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjPlMemPlacesOver.lean#L37-L40

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TypePlaceCover
variable {R : Ranks} (H : Host R)

theorem GlobalTheory.TypePlaceCover.isConjPl_conjPl (w : HeightOneSpectrum (𝓞 H.E)) : IsConjPl H w (conjPl H w) := by sorry
