-- Prove2me | Theorems.hex_ca.hex_29.Thm_PositivityTheory_Xgf_BaseChangeTangents_bcTan_inj
-- name    : PositivityTheory.Xgf.BaseChangeTangents.bcTan_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:56:29.700843+00:00
-- url     : https://prove2.me/theorems/ca29389b-2e0f-5761-bb82-dcfa1e381917
-- title:
--   Base Change Tangents: bc Tan inj
-- statement:
--   The Base Change Tangents construction uses the bc Tan inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/SpMapMonoOfFraction.lean#L163-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/SpMapMonoOfFraction.lean#L163-L174

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_44.hex_f4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SpMapMonoOfFraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.BaseChangeTangents
variable {V K : Type} [CommRing V] [CommRing K] (VK : V →+* K) {G : Over (Sp V)} [GrpObj G] {G' : Over (Sp K)}
  [GrpObj G'] {φ' : G'.left ⟶ G.left} (h : IsGrpPullback G' G (spMap VK) φ')

theorem PositivityTheory.Xgf.BaseChangeTangents.bcTan_inj [IsLocalRing V] (hVK : Function.Injective VK) {w w' : epsAt (𝟙 (Sp V)) ⟶ G}
    (hw : IsTanAt G _ w) (hw' : IsTanAt G _ w') (e : bcTan VK h w = bcTan VK h w') : w = w' := by sorry
