-- Prove2me | Theorems.hex_6c.hex_c7.Thm_GlobalTheory_HeckeFrameShift_hm_eq_of_shift
-- name    : GlobalTheory.HeckeFrameShift.hm_eq_of_shift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:26:44.565167+00:00
-- url     : https://prove2.me/theorems/6cc75969-077a-5d21-a197-9014d1879688
-- title:
--   Hecke Frame Shift: hm eq of shift
-- statement:
--   The Hecke Frame Shift construction uses the hm eq of shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermFormEqOfImSpan.lean#L356-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermFormEqOfImSpan.lean#L356-L377

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_43.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameOfRealizationModels
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_cf.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeSpanMembership
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermFormEqOfImSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Datum ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HeckeFrameShift
open NumberField ReciprocityTheory.ChartRestriction.G.FD Matrix GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {σ : c.F →+* ℂ} {r : ℕ} {U : Unf Xo c σ r} {k k' : U.Comp} {x : (U.X k).dom} {x' : (U.X k').dom}

theorem GlobalTheory.HeckeFrameShift.hm_eq_of_shift (Wt : UnfAt U k x) (Y : UnitAt Wt) (Wt' : UnfAt U k' x') (Y' : UnitAt Wt')
    (N : Matrix (Fin r) (Fin r) D.host.E)
    (hpv : ∀ (u : Fin r → D.host.E) (j : Fin Wt'.g) (j' : Fin Wt.g), (j : ℕ) = j' → perVec Wt' u j = perVec Wt (N *ᵥ u) j')
    (hherm : ∀ u w : Fin r → D.host.E, herm (U.X k).Gm (N *ᵥ u) (N *ᵥ w) = herm (U.X k).Gm u w)
    (hG : (U.X k').Gm = (U.X k).Gm) (hξ : (U.X k').ξ0 = (U.X k).ξ0)
    (j₁ j₂ : Fin Wt'.g) (j₁' j₂' : Fin Wt.g) (h1 : (j₁ : ℕ) = j₁') (h2 : (j₂ : ℕ) = j₂') : Y'.Hm j₁ j₂ = Y.Hm j₁' j₂' := by sorry
