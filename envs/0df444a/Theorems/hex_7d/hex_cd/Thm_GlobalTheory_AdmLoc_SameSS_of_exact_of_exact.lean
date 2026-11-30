-- Prove2me | Theorems.hex_7d.hex_cd.Thm_GlobalTheory_AdmLoc_SameSS_of_exact_of_exact
-- name    : GlobalTheory.AdmLoc.SameSS.of_exact_of_exact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:56:23.537352+00:00
-- url     : https://prove2.me/theorems/7dcd999e-3cc0-49cc-b34b-0023570aaf9d
-- title:
--   Same SS: of exact of exact
-- statement:
--   The Same SS construction uses the of exact of exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSeriesOfExact.lean#L204-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSeriesOfExact.lean#L204-L214

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc
variable {O G : Type} [CommRing O] [Group G]
variable {M M' A A' C C' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O A']
  [AddCommGroup C] [Module O C] [AddCommGroup C'] [Module O C']
variable {π : Representation O G M} {π' : Representation O G M'} {α : Representation O G A}
  {α' : Representation O G A'} {γ : Representation O G C} {γ' : Representation O G C'}

theorem GlobalTheory.AdmLoc.SameSS.of_exact_of_exact {f : A →ₗ[O] M} {p : M →ₗ[O] C}
    (ef : ∀ g x, f (α g x) = π g (f x)) (ep : ∀ g x, p (π g x) = γ g (p x))
    (hf : Function.Injective f) (hp : Function.Surjective p) (H : Function.Exact f p)
    {f' : A' →ₗ[O] M'} {p' : M' →ₗ[O] C'}
    (ef' : ∀ g x, f' (α' g x) = π' g (f' x)) (ep' : ∀ g x, p' (π' g x) = γ' g (p' x))
    (hf' : Function.Injective f') (hp' : Function.Surjective p') (H' : Function.Exact f' p')
    (hA : SameSS α α') (hC : SameSS γ γ') : SameSS π π' := by sorry
