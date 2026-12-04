-- Prove2me | Theorems.hex_7f.hex_5a.Thm_UpperTheory_V_Ws_Ch_chain
-- name    : UpperTheory.V.Ws.Ch.chain
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:30:21.294507+00:00
-- url     : https://prove2.me/theorems/7f5ab7a1-5819-557e-8b40-223ce31df096
-- title:
--   Ch: chain
-- statement:
--   The Ch construction uses the chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ValuationCharacters/ConstOfFinite.lean#L45-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ValuationCharacters/ConstOfFinite.lean#L45-L99

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_a2.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_RedList
import Definitions.hex_68.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_ClChain
import Definitions.hex_09.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_CmOfRegular
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_e5.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_NicePrimeEx
import Definitions.hex_e5.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CurveNorm
import Definitions.hex_c7.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ValuationCharacters_ConstOfFinite
import Theorems.hex_b0.hex_3b.Thm_UpperTheory_V_AlgebraTools_Conn_chain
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

theorem UpperTheory.V.Ws.Ch.chain (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {R : Type} [CommRing R] [Nontrivial R] [Algebra O R] {a b D : ℕ} (π : MvPowerSeries (Fin a) O →ₐ[O] R)
    (f : Fin b → MvPowerSeries (Fin a) O) (hπ : Function.Surjective π) (hk : RingHom.ker π = Ideal.span (Set.range f))
    (hD : b + D ≤ a) {P Q : Ideal R} (hP : P ∈ minimalPrimes R) (hQ : Q ∈ minimalPrimes R) :
    Relation.ReflTransGen (Adj R D) P Q := by sorry
