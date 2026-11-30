-- Prove2me | Theorems.hex_bb.hex_89.Thm_GlobalTheory_Cut_CountL_finite_placesOver
-- name    : GlobalTheory.Cut.CountL.finite_placesOver
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:39:00.927447+00:00
-- url     : https://prove2.me/theorems/bb89dd4f-e7e9-54e8-a8ed-364f01686916
-- title:
--   Count L: finite places Over
-- statement:
--   The Count L construction uses the finite places Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthGlobalCocyclesLeSumPlacesOver.lean#L74-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthGlobalCocyclesLeSumPlacesOver.lean#L74-L82

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_55.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthGlobalCocyclesLeSumPlacesOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.CountL

theorem GlobalTheory.Cut.CountL.finite_placesOver (E : Type) [Field E] [NumberField E] (p : ℕ) (hp : p ≠ 0) :
    (placesOver E p).Finite := by sorry
