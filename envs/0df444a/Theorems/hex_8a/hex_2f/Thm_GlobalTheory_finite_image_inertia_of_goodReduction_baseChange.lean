-- Prove2me | Theorems.hex_8a.hex_2f.Thm_GlobalTheory_finite_image_inertia_of_goodReduction_baseChange
-- name    : GlobalTheory.finite_image_inertia_of_goodReduction_baseChange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:24:07.994634+00:00
-- url     : https://prove2.me/theorems/8a2f5688-5c84-5d41-a9a9-39f71c90ac43
-- title:
--   Global Theory: finite image inertia of good Reduction base Change
-- statement:
--   The Global Theory construction uses the finite image inertia of good Reduction base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteImageInertiaOfPotentialGoodReduction.lean#L33-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteImageInertiaOfPotentialGoodReduction.lean#L33-L72

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_e7.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeBaseChangeFieldAndCommStatement
import Definitions.hex_8c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisSmulEqValuationSubringOverDvrStatement
import Definitions.hex_1e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteIndexSubgroupAutExtendSepClosureStatement
import Definitions.hex_2a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteImageOfMapEqOneOnInfFiniteIndexStatement
import Definitions.hex_89.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaConjMemSmulStatement
import Definitions.hex_5e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaLiftOfPurelyInseparableStatement
import Definitions.hex_39.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepClosureFiniteExtPowMemRangeStatement
import Definitions.hex_16.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectivePointsLargerFieldGaloisStatement
import Definitions.hex_45.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResiduePerfectAndCharStatement
import Definitions.hex_1a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisRepresentationTateModuleBaseChangeEqOneIffStatement
import Definitions.hex_e3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteImageInertiaOfPotentialGoodReduction
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory

theorem GlobalTheory.finite_image_inertia_of_goodReduction_baseChange (h : NeronOggShafarevichSt) (R K Ω : Type) [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [PerfectField (ResidueField R)] [Field K] [Algebra R K]
    [IsFractionRing R K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (V : ValuationSubring Ω)
    (hV : IsAbove R K V.toSubring) (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A] (hA : IsAbelianScheme A)
    (l : ℕ) [Fact l.Prime] (hl : (l : ResidueField R) ≠ 0)
    (L W Ω' : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Algebra W L] [IsFractionRing W L] [Field Ω'] [Algebra L Ω'] [IsSepClosure L Ω']
    [Algebra K Ω'] [IsScalarTower K L Ω'] (hW : IsAbove R K (algebraMap W L).range)
    (hg : HasGoodReduction W L ((Over.pullback (spMap (algebraMap K L))).obj A)) :
    (galTate A l '' (inertia K V : Set (Ω ≃ₐ[K] Ω))).Finite := by sorry
