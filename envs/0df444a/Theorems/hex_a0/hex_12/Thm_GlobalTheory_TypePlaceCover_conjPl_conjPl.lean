-- Prove2me | Theorems.hex_a0.hex_12.Thm_GlobalTheory_TypePlaceCover_conjPl_conjPl
-- name    : GlobalTheory.TypePlaceCover.conjPl_conjPl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:11:30.402591+00:00
-- url     : https://prove2.me/theorems/a012e9c9-e5bd-5f6a-89fe-35205b08e565
-- title:
--   Type Place Cover: conj Pl conj Pl
-- statement:
--   The Type Place Cover construction uses the conj Pl conj Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjPlMemPlacesOver.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjPlMemPlacesOver.lean#L34-L35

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

theorem GlobalTheory.TypePlaceCover.conjPl_conjPl (w : HeightOneSpectrum (𝓞 H.E)) : conjPl H (conjPl H w) = w := by sorry
