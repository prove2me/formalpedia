-- Prove2me | Theorems.hex_63.hex_89.Thm_UpperTheory_V_Ws_Ch_irr
-- name    : UpperTheory.V.Ws.Ch.irr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:28:15.334929+00:00
-- url     : https://prove2.me/theorems/63894a4e-f22c-5bac-8eaa-af4077f6c1e6
-- title:
--   Ch: irr
-- statement:
--   The Ch construction uses the irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ValuationCharacters/ConstOfFinite.lean#L220-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ValuationCharacters/ConstOfFinite.lean#L220-L250

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_a2.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_RedList
import Definitions.hex_68.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_ClChain
import Definitions.hex_09.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_CmOfRegular
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_e5.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_NicePrimeEx
import Definitions.hex_e5.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CurveNorm
import Definitions.hex_c7.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ValuationCharacters_ConstOfFinite
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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

theorem UpperTheory.V.Ws.Ch.irr {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] {Φ : Fr O Γ} {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
    {a : O →+* Λ} (hok : Φ.Ok ((residue Λ).comp a)) {c : PD Φ.ι Γ (ResidueField Λ)} (hc : Φ.IsRes ((residue Λ).comp a) c)
    {R : Type} [CommRing R] [Algebra Λ R] [IsCO Λ R] {P : PD Φ.ι Γ R} (hP : Φ.Lifts a c P) {K : Type} [Field K]
    (φ : R →+* K) (q : Ideal R) (hq : ∀ x, φ x = 0 → x ∈ q) (h : ∀ S ∈ redTypes, ¬ redIdeal S P.r ≤ q) :
    Irr (mapRep φ P.r) := by sorry
