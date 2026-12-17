-- Prove2me | Theorems.hex_ba.hex_a6.Thm_GlobalTheory_VdmCoef_total_eq
-- name    : GlobalTheory.VdmCoef.total_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:14:39.265277+00:00
-- url     : https://prove2.me/theorems/baa69772-9e28-55ad-b9d1-f8aa1ed25d0d
-- title:
--   Vdm Coef: total eq
-- statement:
--   The Vdm Coef construction uses the total eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeBoundaryTermSumIdentity.lean#L190-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeBoundaryTermSumIdentity.lean#L190-L196

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeBoundaryTermSumIdentity
import Theorems.hex_87.hex_dd.Thm_GlobalTheory_FlagFibre_IsBlockSL2Embedding_card
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory GlobalTheory.VdmCoef
variable {ι : Type} [Fintype ι] {r : ι → ℕ}
variable {I : Type} [Fintype I] {c : I → ℝ} {n : I → (Σ a, Fin (r a)) → ℝ}

theorem GlobalTheory.VdmCoef.total_eq {J : Type} [Fintype J] {c' : J → ℝ} {n' : J → (Σ a, Fin (r a)) → ℝ}
    (h : ∑ j, c j • lin (n j) ^ Fintype.card (Σ a, Low (r a)) = vdm r)
    (h' : ∑ j, c' j • lin (n' j) ^ Fintype.card (Σ a, Low (r a)) = vdm r) :
    ∑ j, c j * ∏ t, root (n j) t = ∑ j, c' j * ∏ t, root (n' j) t := by sorry
