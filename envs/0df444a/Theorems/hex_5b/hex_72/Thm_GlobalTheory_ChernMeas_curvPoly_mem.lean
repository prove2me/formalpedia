-- Prove2me | Theorems.hex_5b.hex_72.Thm_GlobalTheory_ChernMeas_curvPoly_mem
-- name    : GlobalTheory.ChernMeas.curvPoly_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T22:57:41.748457+00:00
-- url     : https://prove2.me/theorems/5b724502-6450-5b89-9d33-f8c6f6ae016a
-- title:
--   Chern Meas: curv Poly mem
-- statement:
--   The Chern Meas construction uses the curv Poly mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeasurableChernPolyTopDensity.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeasurableChernPolyTopDensity.lean#L58-L66

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_4d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableChernPolyTopDensity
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
open MvPolynomial GlobalTheory GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.ChernMeas

theorem GlobalTheory.ChernMeas.curvPoly_mem {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (G : V n → Matrix r r ℂ) (i j : r) :
    (fun v => curvPoly G v i j) ∈ measPoly (V n) (Fin n × Fin n) := by sorry
