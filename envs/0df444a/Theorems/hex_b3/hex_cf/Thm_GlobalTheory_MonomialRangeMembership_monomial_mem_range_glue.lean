-- Prove2me | Theorems.hex_b3.hex_cf.Thm_GlobalTheory_MonomialRangeMembership_monomial_mem_range_glue
-- name    : GlobalTheory.MonomialRangeMembership.monomial_mem_range_glue
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:14:15.166663+00:00
-- url     : https://prove2.me/theorems/b3cf9b11-f35b-540b-87d7-c015c78a1c5b
-- title:
--   Monomial Range Membership: monomial mem range glue
-- statement:
--   The Monomial Range Membership construction uses the monomial mem range glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MonomialMemRangeGlue.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MonomialMemRangeGlue.lean#L9-L18

import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_f9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MonomialMemRangeGlue
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MonomialRangeMembership
open MvPolynomial

theorem GlobalTheory.MonomialRangeMembership.monomial_mem_range_glue {D : Formalism.BasicNotions.D7} {a b : ℕ}
    (m : Formalism.IndefR.Datum.FVar D b a →₀ ℕ) :
    (monomial m (1 : ℂ) : Formalism.IndefR.Links.PolF D b a) ∈
      Set.range (GlobalTheory.Chain.RealIt.glue (D := D) (a := a) (b := b)) := by sorry
