-- Prove2me | Theorems.hex_73.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isProjVar_of_mem_minimalPrimes_c1e13f50ad6f
-- name    : P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isProjVar_of_mem_minimalPrimes_c1e13f50ad6f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:13:45.091821+00:00
-- url     : https://prove2.me/theorems/73ed3bfc-58b5-4066-91de-fcd88de6870e
-- title:
--   P2 M Ground Theory Heights  Heights Inter Base Change is Proj Var of mem minimal Primes c1e13f50ad6f: P2 M Ground Theory Heights  Heights Inter Base Change is Proj Var of mem minimal Primes c1e13f50ad
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Base Change is Proj Var of mem minimal Primes c1e13f50ad6f construction uses the P2 M Ground Theory Heights  Heights Inter Base Change is Proj Var of mem minimal Primes c1e13f50ad6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L85-L91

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
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isProjVar_of_mem_minimalPrimes_c1e13f50ad6f {P0 : Ideal (MRing ι ℚ)} {e : ℕ} (hP : IsProjVarQ P0 e)
    {Z : Ideal (MRing ι ℂ)} (hZ : Z ∈ (extC P0).minimalPrimes) : IsProjVar Z e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«BaseChange».«isProjVar_of_mem_minimalPrimes» := P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isProjVar_of_mem_minimalPrimes_c1e13f50ad6f
