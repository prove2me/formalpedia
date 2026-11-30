-- Prove2me | Theorems.hex_98.hex_0f.Thm_GlobalTheory_ProperLimit_hasCover_of_section
-- name    : GlobalTheory.ProperLimit.hasCover_of_section
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:27:01.559589+00:00
-- url     : https://prove2.me/theorems/980f4cdb-6c2a-5345-ad7c-98f1b838c0ca
-- title:
--   Proper Limit: has Cover of section
-- statement:
--   The Proper Limit construction uses the has Cover of section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversallyClosedOfIsClosedRange.lean#L140-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversallyClosedOfIsClosedRange.lean#L140-L195

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOfIsClosedRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.ProperLimit

theorem GlobalTheory.ProperLimit.hasCover_of_section {X U P S : Scheme.{0}} (p : X ⟶ S) [IsSeparated p] (i : U ⟶ X) [IsOpenImmersion i]
    (t : P ⟶ S) [IsProper t] (j : U ⟶ P) [IsOpenImmersion j] (w : i ≫ p = j ≫ t) (σ : S ⟶ P) (hσ : σ ≫ t = 𝟙 _)
    (hd : ∀ s, σ s ∉ Set.range j) : HasCover p (Set.range i) := by sorry
