-- Prove2me | Theorems.hex_57.hex_40.Thm_GlobalTheory_LocM_Cht_FamPf_rat_core
-- name    : GlobalTheory.LocM.Cht.FamPf.rat_core
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T06:44:11.512396+00:00
-- url     : https://prove2.me/theorems/5740b17f-1f93-5d68-9dba-66bd2801f371
-- title:
--   Fam Pf: rat core
-- statement:
--   The Fam Pf construction uses the rat core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameOfFlagAt.lean#L194-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameOfFlagAt.lean#L194-L233

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartExtensionHolds
import Definitions.hex_3b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFlagBaseHolds
import Definitions.hex_fa.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFrameMoveHolds
import Definitions.hex_5a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartCocycleHolds
import Definitions.hex_68.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTowerHolds
import Definitions.hex_67.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameOfFlagAt
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.FamPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.LocM.Cht.FamPf.rat_core (hE : ExtendSt) (hF : FlagBaseSt) (hM : FrameMoveSt) {C : SCF p} (K : Subfield ↥C.S)
    (Z Z' : Mdl Y i₀) (hc : Z'.i.c.F ≤ Z.i.c.F) {τ : (Y Z.i).X ⟶ (Y Z'.i).X} {mu : SABMap (Y Z.i).t (Y Z'.i).t τ}
    (ht : IsTrans Z'.i Z.i τ mu) (P : PointsOfFlagModel.PtC (Y Z.i) C) (P' : PointsOfFlagModel.PtC (Y Z'.i) C) (hP : P.yt ≫ τ = P'.yt)
    (w : Sp ↥K ⟶ Z.X) (hw : (spMap K.subtype ≫ w) ≫ Z.π = P.x0) (u₁ : Vecs Dw (Y Z.i).t ↥K) (h₁ : Z.FlagAt w u₁)
    (g : Sp ↥C.S ⟶ Z'.X) (hg : g ≫ Z'.π = P'.x0)
    (hf : Z'.FlagAt g (fun σ i => (u₁.bc K.subtype) σ i ≫ mu.φ)) : ∃ w' : Sp ↥K ⟶ Z'.X, spMap K.subtype ≫ w' = g := by sorry
