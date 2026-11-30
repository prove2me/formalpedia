-- Prove2me | Theorems.hex_5b.hex_be.Thm_GlobalTheory_Cut_LocCoc_inCut_of_cocW
-- name    : GlobalTheory.Cut.LocCoc.inCut_of_cocW
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:29:14.239077+00:00
-- url     : https://prove2.me/theorems/5bbea193-b116-4b4f-b47f-6fab3d967725
-- title:
--   Loc Coc: in Cut of coc W
-- statement:
--   The Loc Coc construction uses the in Cut of coc W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalisedGlobalCocyclesInLocalSpan.lean#L140-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalisedGlobalCocyclesInLocalSpan.lean#L140-L184

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_d5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalisedGlobalCocyclesInLocalSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.LocCoc
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (S : IdempotentChoiceData D.nd i)
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

theorem GlobalTheory.Cut.LocCoc.inCut_of_cocW (Xs : Set (D.nd.X i)) {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i))
    (ψ : (S.X' → MatN D.nd i) → Matrix (Fin k) (Fin k) (D.nd.O i))
    (hψ : ∀ γ, ψ (fun x' => rTwO D.nd i r (S.p x') γ) = M γ)
    (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (f : GE D.nd → KOG (D.nd.O i) k) (hf : f ∈ cocW i r S Xs ψ) : InCut i r Xs M w hw f := by sorry
