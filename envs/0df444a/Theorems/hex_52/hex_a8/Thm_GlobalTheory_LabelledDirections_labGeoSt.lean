-- Prove2me | Theorems.hex_52.hex_a8.Thm_GlobalTheory_LabelledDirections_labGeoSt
-- name    : GlobalTheory.LabelledDirections.labGeoSt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:51:33.424457+00:00
-- url     : https://prove2.me/theorems/52a87771-8812-44b9-9dd7-6116a00ce362
-- title:
--   Labelled Directions: lab Geo St
-- statement:
--   The Labelled Directions construction uses the lab Geo St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/GeZeroOfIsIntegral.lean#L55-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/GeZeroOfIsIntegral.lean#L55-L133

import Mathlib
import Definitions.hex_d4.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_HostTraceIdentity
import Definitions.hex_28.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SaturationChartsHolds
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Definitions.hex_d6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EigenvectorMemSpanBlockOfBasis
import Definitions.hex_7b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_SaturatedBlocksSummand
import Definitions.hex_7d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_VVAlgebraMapNonnegDvr
import Definitions.hex_97.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GeZeroOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj Formalism.L2.FormalSeriesBounds NumberField
open GlobalTheory GlobalTheory.LabelledDirections

theorem GlobalTheory.LabelledDirections.labGeoSt : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], Formalism.L2.FormalSeriesBounds.LabGeoSt Xo c := by sorry
