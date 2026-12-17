-- Prove2me | Theorems.hex_68.hex_b3.Thm_GlobalTheory_BdSec_ratVal_prod_pow
-- name    : GlobalTheory.BdSec.ratVal_prod_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:33:12.090927+00:00
-- url     : https://prove2.me/theorems/68b306bd-3501-5936-8283-07aabfde4a41
-- title:
--   Bd Sec: rat Val prod pow
-- statement:
--   The Bd Sec construction uses the rat Val prod pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPotentialOfMetricExists.lean#L368-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPotentialOfMetricExists.lean#L368-L379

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
open scoped ContDiff
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {σ : F →+* ℂ} {m : ℕ} {C : Fin m → Closeds Y.X}
  {n : Fin m → Pts Y σ → ℝ} (hn : ∀ i, IsDivNorm (Y.an σ) (C i) (n i)) (mu : Fin m → ℕ)
omit [NumberField F]

theorem GlobalTheory.BdSec.ratVal_prod_pow {ι : Type} {z : Pts Y σ} (a : ι → Y.Fn) (k : ι → ℕ) (ha : ∀ i, RegAt (under z) (a i)) (s : Finset ι) :
    RegAt (under z) (∏ i ∈ s, a i ^ k i) ∧ ratVal (∏ i ∈ s, a i ^ k i) z = ∏ i ∈ s, ratVal (a i) z ^ k i := by sorry
