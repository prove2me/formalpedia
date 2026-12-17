-- Prove2me | Theorems.hex_89.hex_08.Thm_GlobalTheory_ShFam_MetsTest_pn_lieFac
-- name    : GlobalTheory.ShFam.MetsTest.pn_lieFac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:39:34.261019+00:00
-- url     : https://prove2.me/theorems/89086a74-b95e-5070-8fff-fee23551fe97
-- title:
--   Mets Test: pn lie Fac
-- statement:
--   The Mets Test construction uses the pn lie Fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TendstoCutWt.lean#L135-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TendstoCutWt.lean#L135-L146

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
import Definitions.hex_6c.hex_52.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TendstoCutWt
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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.ShFam.Pad GlobalTheory.ShFam ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TrueGeo
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.MetsTest
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (x : ToroidalCompactificationData s)
  {σ σ' : κ.c.F →+* ℂ} {y : CxPts (genStr s.T.Z) σ}

theorem GlobalTheory.ShFam.MetsTest.pn_lieFac (Φ : s.Flag) (k : s.Comp) {σ : D.what₂.LL →+* ℂ} {p : Pts (Φ.C k).Y σ} {g : (Φ.C k).FrameAt p}
    (hg : IsHodgeFrame s.U _ g) (a : (D.host.E →+* ℂ) × ℕ → ℕ) {f : (Φ.C k).Y.Fn}
    (h : IsCoord (Φ.C k) p.1 g (fun z => -(a (z.1, z.2) : ℤ)) f 1) :
    (cxSt D.what₂.LL).pn _ σ _ (metsOf x Φ k none σ fun z => -(a (z.1, z.2) : ℤ)) ((cxSt D.what₂.LL).cx _ σ f) p =
      Formalism.L2.PjFree.lieFac S.Dw (xiR D) a ^ 2 := by sorry
