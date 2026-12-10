-- Prove2me | Theorems.hex_6c.hex_cb.Thm_Formalism_MainNotions_Proposition5Numerics_fact_arith
-- name    : Formalism.MainNotions.Proposition5Numerics.fact_arith
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:36:27.668876+00:00
-- url     : https://prove2.me/theorems/6ccb0a06-73a4-5941-a50c-f7e3510b84ce
-- title:
--   Proposition5 Numerics: fact arith
-- statement:
--   The Proposition5 Numerics construction uses the fact arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PickCore.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PickCore.lean#L20-L21

import Definitions.hex_a0.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickVal
import Definitions.hex_37.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.Proposition5Numerics.fact_arith (a b c d : ℤ) (h : a = b + c + d + 0 + 0) : a = b + c + d := by sorry
