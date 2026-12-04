-- Prove2me | Theorems.hex_b0.hex_da.Thm_GlobalTheory_WeilDeligne_WD_noMonodromy_of_inertia_separable_charpoly
-- name    : GlobalTheory.WeilDeligne.WD.noMonodromy_of_inertia_separable_charpoly
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:21:24.513191+00:00
-- url     : https://prove2.me/theorems/b0da43fb-641b-5e79-9e87-e4a888c7722a
-- title:
--   WD: no Monodromy of inertia separable charpoly
-- statement:
--   The WD construction uses the no Monodromy of inertia separable charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NoMonodromyOfInertiaSeparableCharpoly.lean#L46-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NoMonodromyOfInertiaSeparableCharpoly.lean#L46-L60

import Mathlib
import Definitions.hex_30.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAttachedHodge
import Definitions.hex_51.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoMonodromyOfInertiaSeparableCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial Formalism.L2.Host GlobalTheory.Pst GlobalTheory.GalOfCusp GlobalTheory.TripleLocal GlobalTheory.TypeLeaf

theorem GlobalTheory.WeilDeligne.WD.noMonodromy_of_inertia_separable_charpoly (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (x : GlobalTheory.WeilDeligne.WD h) :
    ∀ σ ∈ Ine (F := E) A, (x.inePol σ).Separable → x.mono0 := by sorry
