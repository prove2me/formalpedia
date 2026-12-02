-- Prove2me | Theorems.hex_d6.hex_a0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_exists_scale
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_exists_scale
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:38:47.88844+00:00
-- url     : https://prove2.me/theorems/d6a0f6fd-ae83-55e3-a543-322a26720619
-- title:
--   B5: br exists scale
-- statement:
--   The B5 construction uses the br exists scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/PeriodRelations/BrExistsSqInv.lean#L32-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/PeriodRelations/BrExistsSqInv.lean#L32-L89

import Definitions.hex_36.hex_7c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_Bridge
import Definitions.hex_83.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EpsteinZeta_Homothety
import Definitions.hex_41.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_BrExistsSqInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
open NumberField Classical
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (IsLat jL Uniformization CMTransitive LinkPer KroneckerLimit DedekindFactor)
open Formalism.MainNotions.TaylorLogMetric (lamConj lamOf embT meanLogOm DataIn tor0 IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice per22 logOmVal)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_exists_scale (Λ₀ : AddSubgroup ℂ) (h0 : discr Λ₀ ≠ 0) (a b : ℂ)
    (hab : a ^ 3 - 27 * b ^ 2 ≠ 0) (hj : 1728 * a ^ 3 / (a ^ 3 - 27 * b ^ 2) = jL Λ₀) :
    ∃ c : ℂ, c ≠ 0 ∧ g2 (c • Λ₀) = a ∧ g3 (c • Λ₀) = b := by sorry
