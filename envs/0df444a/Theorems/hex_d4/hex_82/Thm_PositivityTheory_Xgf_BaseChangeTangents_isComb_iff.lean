-- Prove2me | Theorems.hex_d4.hex_82.Thm_PositivityTheory_Xgf_BaseChangeTangents_isComb_iff
-- name    : PositivityTheory.Xgf.BaseChangeTangents.isComb_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:56:04.05389+00:00
-- url     : https://prove2.me/theorems/d482d7f7-2770-51f6-b5c1-3b7a4d3669d9
-- title:
--   Base Change Tangents: is Comb iff
-- statement:
--   The Base Change Tangents construction uses the is Comb iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/SpMapMonoOfFraction.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/SpMapMonoOfFraction.lean#L17-L26

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_44.hex_f4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SpMapMonoOfFraction
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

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
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {R : Type} [CommRing R] {x : Sp R ⟶ S}

theorem PositivityTheory.Xgf.BaseChangeTangents.isComb_iff {n : ℕ} (c : Fin n → R) (v : Fin n → (epsAt x ⟶ G)) (w : epsAt x ⟶ G) :
    IsComb c v w ↔ w = (List.ofFn fun i => LieTangent.epsScale x (c i) ≫ v i).prod := by sorry
