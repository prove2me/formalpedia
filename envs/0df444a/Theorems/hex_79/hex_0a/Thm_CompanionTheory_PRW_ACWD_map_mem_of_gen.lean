-- Prove2me | Theorems.hex_79.hex_0a.Thm_CompanionTheory_PRW_ACWD_map_mem_of_gen
-- name    : CompanionTheory.PRW.ACWD.map_mem_of_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:17:49.179626+00:00
-- url     : https://prove2.me/theorems/790af065-0579-5937-9206-c169fb4126fa
-- title:
--   ACWD: map mem of gen
-- statement:
--   The ACWD construction uses the map mem of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PadicUnitaryWeights/CrystallineUnitParts/FinExtIsClosed.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PadicUnitaryWeights/CrystallineUnitParts/FinExtIsClosed.lean#L17-L31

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

theorem CompanionTheory.PRW.ACWD.map_mem_of_gen (θ : E) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (φ : E →+* Qbar l) (L : FinExt l)
    (h : φ θ ∈ L.1) (y : E) : φ y ∈ L.1 := by sorry
