-- Prove2me | Theorems.hex_d0.hex_ee.Thm_GlobalTheory_ShFam_InterpSmooth_mix_sm
-- name    : GlobalTheory.ShFam.InterpSmooth.mix_sm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:25:05.177658+00:00
-- url     : https://prove2.me/theorems/d0ee709c-24bc-5422-9c7c-31aa923252b3
-- title:
--   Interp Smooth: mix sm
-- statement:
--   The Interp Smooth construction uses the mix sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenMetricSmoothOfHodge.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenMetricSmoothOfHodge.lean#L46-L52

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_af.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodge
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.InterpSmooth
variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {U : Set E'}
variable {n : ℕ}

theorem GlobalTheory.ShFam.InterpSmooth.mix_sm {s : E' → ℝ} {A B : E' → Matrix (Fin n) (Fin n) ℂ} (hs : ContDiffOn ℝ ∞ s U) (hA : EntSm A U)
    (hB : EntSm B U) : EntSm (fun v => mix (s v) (A v) (B v)) U := by sorry
