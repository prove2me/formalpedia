-- Prove2me | Theorems.hex_49.hex_e4.Thm_GlobalTheory_T_exists_sections_on_open_pull
-- name    : GlobalTheory.T.exists_sections_on_open_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:37:24.418491+00:00
-- url     : https://prove2.me/theorems/49e4704f-3216-5c15-8367-6e4c398a4804
-- title:
--   T: exists sections on open pull
-- statement:
--   The T construction uses the exists sections on open pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSectionsOnOpenPullStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSectionsOnOpenPullStatement.lean#L11-L12

import Mathlib
import Definitions.hex_30.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionsOnOpenPull
import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_3a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionsOnOpenPullStatement
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.Reg GlobalTheory.FlagMod
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_sections_on_open_pull : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* c.F} {β' : O' →+* c.F} (Y : Model Xo c β) (Y' : Model Xo c β') (v : Y'.X ⟶ Y.X), SABMap Y'.t Y.t v → ∀ (M : MChart Y) (U' : Y'.X.Opens), U' ≤ v ⁻¹ᵁ M.U → ∃ θ : (∀ i, Γ(Y'.t.G.left, Y'.t.G.hom ⁻¹ᵁ U' ⊓ Y'.t.PP.L.U i)), θ ∈ secOn Y'.t.PP.L (Y'.t.G.hom ⁻¹ᵁ U') ∧ ∀ y ∈ U', ∃ (g : Y'.t.G.left) (i : Y'.t.PP.L.ι), Y'.t.G.hom g = y ∧ g ∈ Y'.t.G.left.basicOpen (θ i) := by sorry
