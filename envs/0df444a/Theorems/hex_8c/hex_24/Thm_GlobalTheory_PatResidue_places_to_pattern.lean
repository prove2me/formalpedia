-- Prove2me | Theorems.hex_8c.hex_24.Thm_GlobalTheory_PatResidue_places_to_pattern
-- name    : GlobalTheory.PatResidue.places_to_pattern
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:22:35.95407+00:00
-- url     : https://prove2.me/theorems/8c2459c2-049e-5e5c-b804-b7c3c54f836d
-- title:
--   Pat Residue: places to pattern
-- statement:
--   The Pat Residue construction uses the places to pattern property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymChainPatternIffPlaceConditions.lean#L50-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymChainPatternIffPlaceConditions.lean#L50-L104

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedLevelPatternToFramePlaces
import Definitions.hex_95.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymChainPatternIffPlaceConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
open GlobalTheory GlobalTheory.PatResidue

theorem GlobalTheory.PatResidue.places_to_pattern (F : Type) [Zero F] [One F] (κ ρ l τ j : ℕ) (R : ℕ → ℕ → F) :
    ((∀ p', p' < κ + l → R p' p' = 1 ∧ ∀ p, p < κ + l + j * τ → p ≠ p' →
        (κ + l ≤ p ∨ symIdx κ ρ p' < symIdx κ ρ p ∨ (p' = κ + ρ ∧ p < κ)) → R p p' = 0) ∧
      (∀ p p', κ + l ≤ p' → p' < κ + l + j * τ → p < κ + l + j * τ →
        (p' - (κ + l)) / τ < (p - (κ + l)) / τ → R p p' = 0)) →
    (∀ (a b : Ix (Fin κ ⊕ Fin l) (Fin τ) j), ¬ FreeIx ρ a b → R (zPos a) (zPos b) = if a = b then 1 else 0) := by sorry
