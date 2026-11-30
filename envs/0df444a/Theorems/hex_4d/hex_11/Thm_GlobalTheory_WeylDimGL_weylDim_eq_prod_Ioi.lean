-- Prove2me | Theorems.hex_4d.hex_11.Thm_GlobalTheory_WeylDimGL_weylDim_eq_prod_Ioi
-- name    : GlobalTheory.WeylDimGL.weylDim_eq_prod_Ioi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:26:44.927233+00:00
-- url     : https://prove2.me/theorems/4d112b4c-421b-5127-b453-fbb135a8d88f
-- title:
--   Weyl Dim GL: weyl Dim eq prod Ioi
-- statement:
--   The Weyl Dim GL construction uses the weyl Dim eq prod Ioi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/FiniteDimensionalNablaSq.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/FiniteDimensionalNablaSq.lean#L26-L34

import Mathlib
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_28.hex_e5.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_FiniteDimensionalNablaSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.WeylDimGL

theorem GlobalTheory.WeylDimGL.weylDim_eq_prod_Ioi (n : ℕ) (lam : Fin n → ℤ) :
    Formalism.CountingSumsFrames.weylDim n lam = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      ((lam i : ℚ) - (lam j : ℚ) + ((j : ℕ) : ℚ) - ((i : ℕ) : ℚ)) / (((j : ℕ) : ℚ) - ((i : ℕ) : ℚ)) := by sorry
