-- Prove2me | Theorems.hex_6b.hex_5d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TorusThetaNorms_TorusAt_exists_col_conj
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TorusThetaNorms.TorusAt.exists_col_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:01:25.670094+00:00
-- url     : https://prove2.me/theorems/6b5dd31f-e605-415d-ae23-e0c2792f8851
-- title:
--   Torus At: exists col conj
-- statement:
--   The Torus At construction uses the exists col conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/PoincareCuspForms/TorusThetaNorms.lean#L102-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/PoincareCuspForms/TorusThetaNorms.lean#L102-L107

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_48.hex_1a.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_TorusThetaNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TorusThetaNorms
open NumberField Complex ReciprocityTheory.ChartRestriction.G
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
open GlobalTheory.IndefiniteRowSideFullHecke.TorusThetaNorms.TorusAt
variable {D : FD.Data E r} {w0 : 𝓞 E} {x : FD.Frame D.Ψ r} (T : TorusAt D w0 x)

theorem GlobalTheory.IndefiniteRowSideFullHecke.TorusThetaNorms.TorusAt.exists_col_conj (τ : D.Ψ) (i : Fin (T.X.dim (ComplexEmbedding.conjugate τ.1))) :
    ∃ a : Fin r, (a : ℕ) + i + 1 = D.p0 := by sorry
