-- Prove2me | Theorems.hex_4a.hex_92.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OrthonormalLatticeThetaValues_perVec_lat
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues.perVec_lat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:06:10.014473+00:00
-- url     : https://prove2.me/theorems/4a92b460-930a-56dc-9e67-bf504bc9c6e3
-- title:
--   Orthonormal Lattice Theta Values: per Vec lat
-- statement:
--   The Orthonormal Lattice Theta Values construction uses the per Vec lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/RealPoints.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/RealPoints.lean#L46-L47

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_3e.hex_09.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsPointedOfIsHkIsog
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues
open NumberField Matrix
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.PullbackSections
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {σ : c.F →+* ℂ} {r : ℕ} {U : Unf Xo c σ r} {k : U.Comp} {x : (U.X k).dom}

theorem GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues.perVec_lat (Wt : UnfAt U k x) (a : (Wt.F.Di (Wt.ik k)).La) :
    perVec Wt (Wt.φ k a : Fin r → D.host.E) = Wt.Pm a := by sorry
