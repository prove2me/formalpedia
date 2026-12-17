-- Prove2me | Theorems.hex_81.hex_3b.Thm_GlobalTheory_InterpMetricLog_cmp_hodge
-- name    : GlobalTheory.InterpMetricLog.cmp_hodge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:12:30.198713+00:00
-- url     : https://prove2.me/theorems/813b5ce2-c537-5434-9c0c-6b1ef6d08d61
-- title:
--   Interp Metric Log: cmp hodge
-- statement:
--   The Interp Metric Log construction uses the cmp hodge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TruncatedPotentialLogGrowth.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TruncatedPotentialLogGrowth.lean#L21-L32

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_22.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLnRatioMetLe
import Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialLogGrowth
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open AlgebraicGeometry CategoryTheory Matrix GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.GradedCompare
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.InterpMetricLog
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}

theorem GlobalTheory.InterpMetricLog.cmp_hodge (x : ToroidalCompactificationData s) {C : ℝ} (hC : x.IsMuExp C) (σ : κ.c.F →+* ℂ) (y : CxPts (genStr s.T.Z) σ)
    (hy : ¬ LiesIn y (genBd s.T.Z)) (g : EigFrame s.T.Z σ (y.1 ≫ genι s.T.Z)) (τ : D.host.E →+* ℂ) :
    Cmp (x.r σ y ^ C) ((x.eigMet σ).gram y g τ) ((x.hodge σ).gram y g τ) := by sorry
