-- Prove2me | Theorems.hex_9d.hex_99.Thm_GlobalTheory_TypePlacesExhaust_conjPl_injective
-- name    : GlobalTheory.TypePlacesExhaust.conjPl_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:41:25.433503+00:00
-- url     : https://prove2.me/theorems/9d994339-1c4f-5100-9df6-69d3cf4d2ce3
-- title:
--   Type Places Exhaust: conj Pl injective
-- statement:
--   The Type Places Exhaust construction uses the conj Pl injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqPlGwOrIsConjPl.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqPlGwOrIsConjPl.lean#L28-L34

import Mathlib
import Definitions.hex_4f.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharAbove
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_5e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqPlGwOrIsConjPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.TypePlacesExhaust
variable {R : Ranks} (H : Host R)
variable {H}

theorem GlobalTheory.TypePlacesExhaust.conjPl_injective : Function.Injective (conjPl H) := by sorry
