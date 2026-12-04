-- Prove2me | Theorems.hex_98.hex_f4.Thm_GlobalTheory_FBDescent_exists_act
-- name    : GlobalTheory.FBDescent.exists_act
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T07:07:46.862222+00:00
-- url     : https://prove2.me/theorems/98f4bb63-971f-57fa-9f18-0cc1d4b01679
-- title:
--   FBDescent: exists act
-- statement:
--   The FBDescent construction uses the exists act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartFormalBiext.lean#L75-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartFormalBiext.lean#L75-L104

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeNabValBaseChange
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FBDescent
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FBMap
variable {R k : Type} [CommRing R] [CommRing k] {f : R →+* k} {d : ℕ}
variable {O : Type} [CommRing O]

theorem GlobalTheory.FBDescent.exists_act (hf : Function.Injective f) {G : FGLaw k d} (A : OAct O G) (G' : FGLaw R d)
    (hF : G.F = mapPt f G'.F) (act : O → Pt R 1 d) (hA : ∀ a, A.act a = mapPt f (act a)) :
    ∃ A' : OAct O G', A'.act = act := by sorry
