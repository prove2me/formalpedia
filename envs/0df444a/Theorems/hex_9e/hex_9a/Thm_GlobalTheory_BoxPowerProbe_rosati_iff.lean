-- Prove2me | Theorems.hex_9e.hex_9a.Thm_GlobalTheory_BoxPowerProbe_rosati_iff
-- name    : GlobalTheory.BoxPowerProbe.rosati_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:03:53.966618+00:00
-- url     : https://prove2.me/theorems/9e9ae96c-9add-56ee-8112-f447df80cf98
-- title:
--   Box Power Probe: rosati iff
-- statement:
--   The Box Power Probe construction uses the rosati iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ConclusionNotEmpty.lean#L162-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ConclusionNotEmpty.lean#L162-L170

import Mathlib
import Definitions.hex_f6.hex_82.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowPf
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerRosatiTauBalAction
import Definitions.hex_2a.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesMetRankOne
import Definitions.hex_5c.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_InhTate
import Definitions.hex_e6.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ConclusionNotEmpty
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Out.InhTate
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BoxPowerProbe

theorem GlobalTheory.BoxPowerProbe.rosati_iff {R : Type} [CommRing R] [IsDomain R] {D' D : DegPre R} {n : ℕ} (pD : IsPowDeg D' D (n + 1))
    (f g : D.P.A ⟶ D.P.A) (f' g' : D'.P.A ⟶ D'.P.A) (hf : IsMonHom f) (hg : IsMonHom g)
    (ef : ∀ i, f' ≫ pD.pw.pr i = pD.pw.pr i ≫ f) (eg : ∀ i, g' ≫ pD.pw.pr i = pD.pw.pr i ≫ g) :
    RosatiAdj D'.P.A D'.P.L f' g' ↔ RosatiAdj D.P.A D.P.L f g := by sorry
