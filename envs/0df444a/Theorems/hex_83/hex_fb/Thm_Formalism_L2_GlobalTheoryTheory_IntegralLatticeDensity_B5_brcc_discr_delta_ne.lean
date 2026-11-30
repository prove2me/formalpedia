-- Prove2me | Theorems.hex_83.hex_fb.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_brcc_discr_delta_ne
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.brcc_discr_delta_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:21:39.121611+00:00
-- url     : https://prove2.me/theorems/83fb0894-f38b-5708-8161-3c7c896c880d
-- title:
--   B5: brcc discr delta ne
-- statement:
--   The B5 construction uses the brcc discr delta ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/PeriodRelations/ConjCls.lean#L125-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/PeriodRelations/ConjCls.lean#L125-L136

import Definitions.hex_0c.hex_ce.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_LeadingConstantNeZero
import Definitions.hex_97.hex_7c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_BrLamConjEq
import Definitions.hex_a0.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_ConjCls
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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.brcc_discr_delta_ne (K : Type) [Field K] [NumberField K] (φ : K →+* ℂ) (𝔟 : Ideal (𝓞 K))
    (δ : ℂ) (h : discr (latI φ 𝔟 δ) = 1) : δ ≠ 0 := by sorry
