-- Prove2me | Theorems.hex_97.hex_de.Thm_GlobalTheory_T_exists_chart_of_open_immersion_preimage
-- name    : GlobalTheory.T.exists_chart_of_open_immersion_preimage
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:07:07.969157+00:00
-- url     : https://prove2.me/theorems/97de4238-4640-50a2-a844-8dba9f6ba3c3
-- title:
--   T: exists chart of open immersion preimage
-- statement:
--   The T construction uses the exists chart of open immersion preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsChartOfOpenImmersionPreimageStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsChartOfOpenImmersionPreimageStatement.lean#L11-L12

import Mathlib
import Definitions.hex_de.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartOfOpenImmersionPreimage
import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_a3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartOfOpenImmersionPreimageStatement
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

theorem GlobalTheory.T.exists_chart_of_open_immersion_preimage : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* c.F} {β' : O' →+* c.F} (Y : Model Xo c β) (Y' : Model Xo c β') (v : Y'.X ⟶ Y.X), IsOpenImmersion v → Nonempty (SABMap Y'.t Y.t v) → ∀ (M : MChart Y) (y : Y'.X), v y ∈ M.U → ∃ M' : MChart Y', y ∈ M'.U := by sorry
