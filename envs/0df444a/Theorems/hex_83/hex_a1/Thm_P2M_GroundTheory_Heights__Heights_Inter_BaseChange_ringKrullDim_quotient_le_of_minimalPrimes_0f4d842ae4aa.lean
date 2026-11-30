-- Prove2me | Theorems.hex_83.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_ringKrullDim_quotient_le_of_minimalPrimes_0f4d842ae4aa
-- name    : P2M_GroundTheory_Heights__Heights_Inter_BaseChange_ringKrullDim_quotient_le_of_minimalPrimes_0f4d842ae4aa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:42:51.525477+00:00
-- url     : https://prove2.me/theorems/83a104a0-ea9a-4450-9dd7-58bd58a6d0f3
-- title:
--   P2 M Ground Theory Heights  Heights Inter Base Change ring Krull Dim quotient le of minimal Primes 0f4d842ae4aa: P2 M Ground Theory Heights  Heights Inter Base Change ring Krull Dim quotient le of min
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Base Change ring Krull Dim quotient le of minimal Primes 0f4d842ae4aa construction uses the P2 M Ground Theory Heights  Heights Inter Base Change ring Krull Dim quotient le of minimal Primes 0f4d842ae4aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L19-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L19-L40

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomogIdeal IsMultiProjPrime)
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.BaseChange

theorem P2M_GroundTheory_Heights__Heights_Inter_BaseChange_ringKrullDim_quotient_le_of_minimalPrimes_0f4d842ae4aa {R : Type*} [CommRing R] (I : Ideal R)
    {N : WithBot ℕ∞} (h : ∀ Z ∈ I.minimalPrimes, ringKrullDim (R ⧸ Z) ≤ N) :
    ringKrullDim (R ⧸ I) ≤ N := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«BaseChange».«ringKrullDim_quotient_le_of_minimalPrimes» := P2M_GroundTheory_Heights__Heights_Inter_BaseChange_ringKrullDim_quotient_le_of_minimalPrimes_0f4d842ae4aa
