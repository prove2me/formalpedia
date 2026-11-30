-- Prove2me | Theorems.hex_4c.hex_ad.Thm_GlobalTheory_TwistDet_exists_subgroup_isUnit
-- name    : GlobalTheory.TwistDet.exists_subgroup_isUnit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:09:41.797129+00:00
-- url     : https://prove2.me/theorems/4cad663d-b2d3-56ed-ab29-bc520ccaf18e
-- title:
--   Twist Det: exists subgroup is Unit
-- statement:
--   The Twist Det construction uses the exists subgroup is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubgroupIsUnit.lean#L75-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubgroupIsUnit.lean#L75-L185

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.AntiRamConj
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7}
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}

theorem GlobalTheory.TwistDet.exists_subgroup_isUnit (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (z : GE N)
    (hg : ∀ s, goodE Y i s) (h8 : ∀ s, characterTwistExists X Y i s) (h0 : ∀ s P, X.hEig i s 0 P = 1) (hz : IsTameInertiaElementAtTwistPrime X i z) :
    ∃ H : Subgroup (GE N), IsOpen (H : Set (GE N)) ∧ H.Normal ∧ ∀ P P' : PlE D.host, Over P P' →
      IsSplitPl D.host P' → P' ∉ X.S0 i →
      (∀ σ : GE N, IsFrob (N.plOm.1 P) (normV P) σ → ∃ g : GE N, g * σ * g⁻¹ * z⁻¹ ∈ H) →
      ∀ s, IsUnit (1 + ∑ n ∈ Finset.Icc 1 D.R.r,
        ((-1 : X.O i) ^ n * ((normV P' : ℕ) : X.O i) ^ (n * (n - 1) / 2)) * X.hEig i s n P') := by sorry
