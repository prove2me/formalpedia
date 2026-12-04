-- Prove2me | Theorems.hex_74.hex_10.Thm_CompanionTheory_PRW_ACWD_exists_big
-- name    : CompanionTheory.PRW.ACWD.exists_big
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:18:30.93759+00:00
-- url     : https://prove2.me/theorems/74107563-3cb3-58b7-aa5d-e1a726507189
-- title:
--   ACWD: exists big
-- statement:
--   The ACWD construction uses the exists big property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PadicUnitaryWeights/CrystallineUnitParts/FinExtIsClosed.lean#L33-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PadicUnitaryWeights/CrystallineUnitParts/FinExtIsClosed.lean#L33-L54

import Mathlib
import Definitions.hex_24.hex_48.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_CrystallineUnitParts_UnitPart
import Definitions.hex_83.hex_f7.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_CrystallineUnitParts_FinExtIsClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc
open GlobalTheory.HeckeGal Polynomial
open CompanionTheory CompanionTheory.PRW CompanionTheory.PRW.ACWD
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime]

theorem CompanionTheory.PRW.ACWD.exists_big (L₁ : FinExt l) (k : ℕ) (hk : 0 < k) (w : HeightOneSpectrum (𝓞 E)) :
    ∃ L₂ : FinExt l, L₁.1 ≤ L₂.1 ∧ (∀ z : Qbar l, z ^ k = 1 → z ∈ L₂.1) ∧
      ∀ (j : {j : w.adicCompletion E →+* Qbar l // Continuous j}) (x : w.adicCompletion E), j.1 x ∈ L₂.1 := by sorry
