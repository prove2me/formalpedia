-- Prove2me | Theorems.hex_8e.hex_45.Thm_GlobalTheory_ProperCurve_mem_of_polynomial_mem
-- name    : GlobalTheory.ProperCurve.mem_of_polynomial_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:25:42.140694+00:00
-- url     : https://prove2.me/theorems/8e457761-3be4-575d-a65c-a9393ae50d60
-- title:
--   Proper Curve: mem of polynomial mem
-- statement:
--   The Proper Curve construction uses the mem of polynomial mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalSubringGenericPoint.lean#L127-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemLocalSubringGenericPoint.lean#L127-L142

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ProperCurve
variable {k K : Type} [Field k] [Field K]
variable [Algebra k[X] K]

theorem GlobalTheory.ProperCurve.mem_of_polynomial_mem (V : ValuationSubring K) (hV : ∀ c : k, algebraMap k[X] K (C c) ∈ V)
    {q : k[X]} (hq : q.natDegree ≠ 0) (h : algebraMap k[X] K q ∈ V) : algebraMap k[X] K X ∈ V := by sorry
