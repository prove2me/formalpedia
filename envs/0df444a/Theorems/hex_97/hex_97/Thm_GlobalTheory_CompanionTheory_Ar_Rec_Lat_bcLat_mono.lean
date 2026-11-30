-- Prove2me | Theorems.hex_97.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_Rec_Lat_bcLat_mono
-- name    : GlobalTheory.CompanionTheory.Ar.Rec.Lat.bcLat_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:18:50.434166+00:00
-- url     : https://prove2.me/theorems/979794ad-044d-50f8-a018-535a049eef78
-- title:
--   Lat: bc Lat mono
-- statement:
--   The Lat construction uses the bc Lat mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/BcMapBcVec.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/BcMapBcVec.lean#L50-L51

import Mathlib
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_f5.hex_30.Def_Formalism_LocalToGlobal_Divisibility_Frames
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_f7.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BcMapBcVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain MeasureTheory
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.Lat
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K L Rl : Type} [Field K] [Field L] [AddCommGroup Rl] [Module K Rl]
variable (φ : K →+* L)

theorem GlobalTheory.CompanionTheory.Ar.Rec.Lat.bcLat_mono (C : Submodule K Rl) {M M' : Set Rl} (h : M ⊆ M') : bcLat φ C M ≤ bcLat φ C M' := by sorry
