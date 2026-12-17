-- Prove2me | Theorems.hex_78.hex_64.Thm_GlobalTheory_BdSec_exists_snc_section
-- name    : GlobalTheory.BdSec.exists_snc_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:50:08.527001+00:00
-- url     : https://prove2.me/theorems/7864ea66-1a5e-5c8a-acc9-50527323de0a
-- title:
--   Bd Sec: exists snc section
-- statement:
--   The Bd Sec construction uses the exists snc section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPotentialOfMetricExists.lean#L483-L496
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPotentialOfMetricExists.lean#L483-L496

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_01.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorPotentialIsSNCBoundary
import Definitions.hex_a4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothRatioOfLocalGenerators
import Definitions.hex_33.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentsLocalSnc
import Definitions.hex_24.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSncPullbackSmooth
import Definitions.hex_1e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorNormPullbackComponent
import Definitions.hex_ea.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentProjectionSmoothStatement
import Definitions.hex_37.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPotentialOfMetricExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open GlobalTheory GlobalTheory.BdSec

theorem GlobalTheory.BdSec.exists_snc_section {F : Type} [Field F] [NumberField F] {Y : Var F} {e : ℕ} {M : Man e} (I : ManIs M Y)
    (a : Fin (M.n + 1)) {m : ℕ} {C : Fin m → Closeds Y.X} {n : Fin m → Pts Y (I.ε a) → ℝ} (hdim : Y.dim = e)
    (hsnc : ∀ y : Y.X, LSncAt Y.X C y) (hn : ∀ i, IsDivNorm (Y.an (I.ε a)) (C i) (n i)) {mu : Fin m → ℕ} {Δ : Y.Dv}
    (hΔ : ∀ y : Y.X, ∃ (g : Y.Fnˣ) (r : Y.X.presheaf.stalk y), Δ.IsEqn y g ∧ algebraMap _ Y.X.functionField r = (g : Y.Fn) ∧
      Ideal.span {r} = ∏ i, stalkId (Scheme.IdealSheafData.vanishingIdeal (C i)) y ^ mu i) :
    ∃ (μ : (cxSt F).Met Y (I.ε a) Δ) (L : LocPot (M.X a)) (s : M.X a → M.X a → ℂ), IsPot (I.pt a) μ L ∧
      IsPotential (M.A a) L ∧ IsSection (M.A a) L s ∧ IsSNC (M.A a) L s mu fun i => {z | under (I.pt a z) ∈ C i} := by sorry
