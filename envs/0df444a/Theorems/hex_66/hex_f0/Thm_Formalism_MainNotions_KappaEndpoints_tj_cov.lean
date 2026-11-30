-- Prove2me | Theorems.hex_66.hex_f0.Thm_Formalism_MainNotions_KappaEndpoints_tj_cov
-- name    : Formalism.MainNotions.KappaEndpoints.tj_cov
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:23:39.10569+00:00
-- url     : https://prove2.me/theorems/66f087a2-0ed0-5c73-9859-89c887c83542
-- title:
--   Kappa Endpoints: tj cov
-- statement:
--   The Kappa Endpoints construction uses the tj cov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KappaEndpoints.lean#L423-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KappaEndpoints.lean#L423-L478

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.HermitianLatticeCounting.S6
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}

theorem Formalism.MainNotions.KappaEndpoints.tj_cov [FiniteDimensional K V] (F F' : FlagD H r) (j : ℕ) (hj : j ≤ r) (c : K) (hN : NFFull F F' j hj c)
    (hA : F.Aniso) (hA' : F'.Aniso) {U : Type} [AddCommGroup U] [Module K U] (q : U → U → K)
    (hq : ∀ w, (∀ w', q w w' = 0) → w = 0) (κ κ' : U →ₗ[K] V)
    (hκ : ∀ w w', H.B (κ w) (κ w') = q w w') (hκ' : ∀ w w', H.B (κ' w) (κ' w') = q w w')
    (hp : ∀ w a, H.B (F.e a) (κ w) = 0) (hp' : ∀ w a, H.B (F'.e a) (κ' w) = 0)
    (hs : ∀ y, (∀ a, H.B (F.e a) y = 0) → ∃ w, y - κ w ∈ F.X)
    (hs' : ∀ y, (∀ a, H.B (F'.e a) y = 0) → ∃ w, y - κ' w ∈ F'.X) :
    ∃ θ : U ≃ₗ[K] U, (∀ w w', q (θ w) (θ w') = q w w') ∧
      ((∀ w p, (∀ y ∈ V0 F F', H.B y p = 0) → κ w - p ∈ F.X → κ' w - p ∈ F'.X) → ∀ w, θ w = w) ∧
      ∀ h : U ≃ₗ[K] U, (∀ w w', q (h w) (h w') = q w w') →
        ∃ σ : V ≃ₗ[K] V, (∀ x y, H.B (σ x) (σ y) = H.B x y) ∧ (∀ y ∈ V0 F F', σ y = y) ∧
          (∀ w, σ (κ w) - κ (h w) ∈ F.X) ∧ (∀ w, σ (κ' w) - κ' (θ.symm (h (θ w))) ∈ F'.X) := by sorry
