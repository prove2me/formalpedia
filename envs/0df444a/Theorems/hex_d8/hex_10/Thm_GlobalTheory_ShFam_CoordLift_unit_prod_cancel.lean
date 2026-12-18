-- Prove2me | Theorems.hex_d8.hex_10.Thm_GlobalTheory_ShFam_CoordLift_unit_prod_cancel
-- name    : GlobalTheory.ShFam.CoordLift.unit_prod_cancel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:12:57.330765+00:00
-- url     : https://prove2.me/theorems/d8102015-a467-5bc4-8d1e-a216e06235f6
-- title:
--   Coord Lift: unit prod cancel
-- statement:
--   The Coord Lift construction uses the unit prod cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagComponentFramePointRelation.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagComponentFramePointRelation.lean#L12-L15

import Mathlib
import Definitions.hex_01.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLUBRangeOfMatch
import Definitions.hex_68.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeGenericAffineOpen
import Definitions.hex_85.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagComponentFramePointRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.DeKeyTrue GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.CoordLift

theorem GlobalTheory.ShFam.CoordLift.unit_prod_cancel {K ι : Type} [CommRing K] [Fintype ι] (t : ι → Kˣ) (n : ι → ℤ) (a : K) :
    ((∏ z, t z ^ n z : Kˣ) : K) * a * ((∏ z, t z ^ (-n z) : Kˣ) : K) = a := by sorry
