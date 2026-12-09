-- Prove2me | Theorems.hex_ce.hex_46.Thm_GlobalTheory_IntFam_exists_closed_mem_basicOpen_of_stableBasis
-- name    : GlobalTheory.IntFam.exists_closed_mem_basicOpen_of_stableBasis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T00:32:53.872068+00:00
-- url     : https://prove2.me/theorems/ce46c785-ffca-5802-9c70-1173778bace9
-- title:
--   Int Fam: exists closed mem basic Open of stable Basis
-- statement:
--   The Int Fam construction uses the exists closed mem basic Open of stable Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StableBasisNonvanishingClosedPoint.lean#L14-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StableBasisNonvanishingClosedPoint.lean#L14-L66

import Mathlib
import Definitions.hex_d1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralCharts
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_65.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StableBasisNonvanishingClosedPoint
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination GlobalTheory.UU Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.IntFam

theorem GlobalTheory.IntFam.exists_closed_mem_basicOpen_of_stableBasis : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (D : DegPre R) (k : ℕ) (α : D.X) (m : ℕ)
    (b : Fin m → SecAb D k α), GlobalTheory.IntFam.StableBasis D k α b → ∀ c : Fin m → R, (∃ i, c i ∉ maximalIdeal R) →
      ∃ (j : Fin 4 → D.P.L.ι) (y : D.P.A.left), D.P.A.hom y = closedPoint R ∧
        y ∈ D.P.A.left.basicOpen ((∑ i, c i • b i).f j) := by sorry
