-- Prove2me | Theorems.hex_8d.hex_7d.Thm_GlobalTheory_LocM_Cht_FamPf_fam_core
-- name    : GlobalTheory.LocM.Cht.FamPf.fam_core
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T06:49:50.565541+00:00
-- url     : https://prove2.me/theorems/8d7d1b34-5382-5280-9045-eb4da1e7ea1a
-- title:
--   Fam Pf: fam core
-- statement:
--   The Fam Pf construction uses the fam core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameOfFlagAt.lean#L113-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameOfFlagAt.lean#L113-L192

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartExtensionHolds
import Definitions.hex_3b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFlagBaseHolds
import Definitions.hex_fa.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFrameMoveHolds
import Definitions.hex_5a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartCocycleHolds
import Definitions.hex_68.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTowerHolds
import Definitions.hex_67.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameOfFlagAt
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open Classical

theorem GlobalTheory.LocM.Cht.FamPf.fam_core (hE : ExtendSt) (hM : FrameMoveSt) (hC : CocycleSt) (hN : N2 Y) {C : SCF p}
    (P : ∀ i : Idx H p, PointsOfFlagModel.PtC (Y i) C)
    (hP : ∀ (i i' : Idx H p) (τ : (Y i').X ⟶ (Y i).X) (mu : SABMap (Y i').t (Y i).t τ), i.l.Dvd i'.l → IsTrans i i' τ mu →
      (P i').yt ≫ τ = (P i).yt)
    (Z : Mdl Y i₀) (y : PtAt Z C) (hy : y.P = P Z.i) (u : Vecs Dw (Y Z.i).t ↥C.S) (hu : Z.FlagAt y.gen u) :
    ∃ fam : Fam Y i₀ C, fam.pt Z = y ∧ ∀ (Z' : Mdl Y i₀) (τ : (Y Z.i).X ⟶ (Y Z'.i).X) (mu : SABMap (Y Z.i).t (Y Z'.i).t τ),
      Z'.i.l.Dvd Z.i.l → IsTrans Z'.i Z.i τ mu →
      (fam.pt Z').gen ≫ Z'.π = (P Z'.i).x0 ∧ Z'.FlagAt (fam.pt Z').gen (fun σ i => u σ i ≫ mu.φ) := by sorry
