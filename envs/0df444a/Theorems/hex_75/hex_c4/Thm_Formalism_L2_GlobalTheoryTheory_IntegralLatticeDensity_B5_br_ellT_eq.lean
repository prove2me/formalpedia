-- Prove2me | Theorems.hex_75.hex_c4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_ellT_eq
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_ellT_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:59:08.33467+00:00
-- url     : https://prove2.me/theorems/75c4b08f-7049-5ccc-b068-a674c03e04e2
-- title:
--   B5: br ell T eq
-- statement:
--   The B5 construction uses the br ell T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/PeriodRelations/Period.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/PeriodRelations/Period.lean#L14-L15

import Definitions.hex_0c.hex_ce.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_LeadingConstantNeZero
import Definitions.hex_25.hex_09.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_NormSum
import Definitions.hex_ef.hex_39.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_Period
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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_ellT_eq (D : D7) (M : IntermediateField ℚ ℂ) [NumberField M] (τ : D.what₂.Tau) :
    Formalism.MainNotions.TaylorLogMetric.ellT D M τ = lineR M (embT D) D.host.AA0 τ := by sorry
