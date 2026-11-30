-- Prove2me | Theorems.hex_a9.hex_d0.Thm_GlobalTheory_CompanionTheory_CupAssocC_term_term
-- name    : GlobalTheory.CompanionTheory.CupAssocC.term_term
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:08:24.794136+00:00
-- url     : https://prove2.me/theorems/a9d0ea0b-10f0-5885-ad81-780c26954602
-- title:
--   Cup Assoc C: term term
-- statement:
--   The Cup Assoc C construction uses the term term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupAssocC.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupAssocC.lean#L12-L26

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

theorem GlobalTheory.CompanionTheory.CupAssocC.term_term (F : C ⥤ ModuleCat.{w} R) {p m n : ℕ} (s : ComposableArrows C n) (f : Cn F p)
    (g : Fin (m + 1) → Fin (n + 1)) (hg : Monotone g) (g' : Fin (p + 1) → Fin (m + 1)) (hg' : Monotone g') :
    (F.map (s.map (homOfLE (Fin.le_last (g (Fin.last m)))))).hom (term F (hg.functor ⋙ s) f g' hg') =
      term F s f (g ∘ g') (hg.comp hg') := by sorry
