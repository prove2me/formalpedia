-- Prove2me | Theorems.hex_d3.hex_5c.Thm_UpperTheory_V_Ws_Ch_nice
-- name    : UpperTheory.V.Ws.Ch.nice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:28:15.184657+00:00
-- url     : https://prove2.me/theorems/d35c21c3-c8a7-56ed-b3ca-8374b1a6a412
-- title:
--   Ch: nice
-- statement:
--   The Ch construction uses the nice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ValuationCharacters/ConstOfFinite.lean#L101-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ValuationCharacters/ConstOfFinite.lean#L101-L124

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_a2.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_RedList
import Definitions.hex_68.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_ClChain
import Definitions.hex_09.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_CmOfRegular
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_e5.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_NicePrimeEx
import Definitions.hex_e5.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CurveNorm
import Definitions.hex_c7.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ValuationCharacters_ConstOfFinite
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Ch

theorem UpperTheory.V.Ws.Ch.nice {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (ϖ : R) (hϖ : ϖ ∈ maximalIdeal R) (N : ℕ)
    (hN : 1 ≤ N) {ι κ : Type} [Finite ι] [Finite κ] (a : ι → Ideal R) (b : κ → Ideal R)
    (ha : ∀ i, ringKrullDim (R ⧸ a i) < N)
    (hb : ∀ k, ∀ q : Ideal R, q.IsPrime → b k ≤ q → (∀ i, ¬ a i ≤ q) → ringKrullDim (R ⧸ q) < N)
    (I : Ideal R) (hI : ((N + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I)) :
    ∃ p : Ideal R, p.IsPrime ∧ I ≤ p ∧ ringKrullDim (R ⧸ p) = 1 ∧ ϖ ∈ p ∧ (∀ i, ¬ a i ≤ p) ∧ ∀ k, ¬ b k ≤ p := by sorry
