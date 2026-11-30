-- Prove2me | Theorems.hex_97.hex_37.Thm_GlobalTheory_CompanionTheory_CupAssocC_term_cupC
-- name    : GlobalTheory.CompanionTheory.CupAssocC.term_cupC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:08:23.743529+00:00
-- url     : https://prove2.me/theorems/9737f04b-4741-5dc6-bbd9-c56acee8b076
-- title:
--   Cup Assoc C: term cup C
-- statement:
--   The Cup Assoc C construction uses the term cup C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupAssocC.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupAssocC.lean#L36-L43

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CupAssocC
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]

theorem GlobalTheory.CompanionTheory.CupAssocC.term_cupC {F₁ : C ⥤ ModuleCat.{w} R} {F₂ : C ⥤ ModuleCat.{w'} R} {F₃ : C ⥤ ModuleCat.{w''} R}
    (P : Pairing F₁ F₂ F₃) {p q a n : ℕ} (h : p + q = a) (f : Cn F₁ p) (g : Cn F₂ q)
    (s : ComposableArrows C n) (θ : Fin (a + 1) → Fin (n + 1)) (hθ : Monotone θ) :
    term F₃ s (P.cupC h f g) θ hθ =
      P.μ _ (term F₁ s f (θ ∘ front h) (hθ.comp (front_mono h)))
        (term F₂ s g (θ ∘ back h) (hθ.comp (back_mono h))) := by sorry
