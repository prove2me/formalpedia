-- Prove2me | Theorems.hex_a8.hex_cd.Thm_GlobalTheory_WeylDimGL_finiteDimensional_nablaSq
-- name    : GlobalTheory.WeylDimGL.finiteDimensional_nablaSq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:22:49.61315+00:00
-- url     : https://prove2.me/theorems/a8cdaffc-5873-5944-afa0-03944ea9c981
-- title:
--   Weyl Dim GL: finite Dimensional nabla Sq
-- statement:
--   The Weyl Dim GL construction uses the finite Dimensional nabla Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/FiniteDimensionalNablaSq.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/FiniteDimensionalNablaSq.lean#L36-L42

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

theorem GlobalTheory.WeylDimGL.finiteDimensional_nablaSq (K : Type) [Field K] (n : ℕ) (lam : DomWeight n) :
    FiniteDimensional K (nablaSq K n lam) := by sorry
