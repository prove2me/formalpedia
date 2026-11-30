-- Prove2me | Theorems.hex_d6.hex_89.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContM_mem_of_unif_mul
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContM_mem_of_unif_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:34:05.89847+00:00
-- url     : https://prove2.me/theorems/d689773e-e133-4c9c-a91f-e3bd6db79cb0
-- title:
--   Frobenius Power Series: Cont M mem of unif mul
-- statement:
--   The Frobenius Power Series construction uses the Cont M mem of unif mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DvdCoeffsOfMemSpanDistinguished.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DvdCoeffsOfMemSpanDistinguished.lean#L59-L67

import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContM_mem_of_unif_mul {ϖ : O} (hϖ : Irreducible ϖ) {G : O⟦X⟧} (hG : IsDist G) (k : ℕ)
    {H : O⟦X⟧} (h : C ϖ ^ k * H ∈ Ideal.span {G, C ϖ ^ (k + 1)}) :
    H ∈ Ideal.span {G, C ϖ} := by sorry
