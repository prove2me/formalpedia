-- Prove2me | Theorems.hex_64.hex_5f.Thm_GlobalTheory_Harm_basisComponent_sum
-- name    : GlobalTheory.Harm.basisComponent_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:45:48.436383+00:00
-- url     : https://prove2.me/theorems/645f5653-463c-4ffc-bfda-e216c3983df0
-- title:
--   Harm: basis Component sum
-- statement:
--   The Harm construction uses the basis Component sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L40-L48

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix NumberField
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {σ ι : Type*}

theorem GlobalTheory.Harm.basisComponent_sum (b : Module.Basis ι R S) (J : Finset ι) (Q : ι → MvPolynomial σ R)
    {i : ι} (hi : i ∈ J) :
    basisComponent b i (∑ j ∈ J, b j • MvPolynomial.map (algebraMap R S) (Q j)) = Q i := by sorry
