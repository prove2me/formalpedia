-- Prove2me | Theorems.hex_5d.hex_8f.Thm_GlobalTheory_UnitaryBC_SatEx_exists_spherical
-- name    : GlobalTheory.UnitaryBC.SatEx.exists_spherical
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:44:58.175781+00:00
-- url     : https://prove2.me/theorems/5d8f9130-2987-5f21-b2a6-5063fcb09650
-- title:
--   Sat Ex: exists spherical
-- statement:
--   The Sat Ex construction uses the exists spherical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSatakeParameterDefiniteUnitaryInertPlace.lean#L53-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSatakeParameterDefiniteUnitaryInertPlace.lean#L53-L77

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_8d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSatakeParameterSphericalUnramifiedUnitary
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSatakeParameterDefiniteUnitaryInertPlace
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.CuspRep.LocEx Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.SatEx
variable {G H : Type} [Group G] [Group H]
variable [TopologicalSpace H] {π : Submodule ℂ (G → ℂ)} {hst : ∀ x, ∀ φ ∈ π, rightReg ℂ G ℂ x φ ∈ π}
  {j : H →* G} {p : G →* H} {Z : Subgroup G}

theorem GlobalTheory.UnitaryBC.SatEx.exists_spherical [IsTopologicalGroup H]
    (hirr : ∀ W ≤ π, (∀ x, ∀ φ ∈ W, rightReg ℂ G ℂ x φ ∈ W) → W = ⊥ ∨ W = π)
    (hdec : ∀ x, (j (p x))⁻¹ * x ∈ Z) (hZ : ∀ x ∈ Z, ∀ h, x * j h = j h * x) (hsm : IsSmooth (pull π hst j))
    {K : Subgroup H} (hKo : IsOpen (K : Set H)) (hK : IsCompact (K : Set H)) {φ : π} (h0 : φ ≠ 0)
    (hφ : φ ∈ fixed (pull π hst j) K) (U : Submodule ℂ π) (hU : ∀ g, ∀ v ∈ U, pull π hst j g v ∈ U) (hφU : φ ∈ U)
    (hfin : ∀ K' : Subgroup H, IsOpen (K' : Set H) → FiniteDimensional ℂ ↥(U ⊓ fixed (pull π hst j) K')) :
    ∃ σ : SmIrr H, IsAdmissible σ.ρ ∧ GlobalTheory.LGrp.IsSpherical σ.ρ K ∧
      ∃ f : σ.V →ₗ[ℂ] π, f ≠ 0 ∧ ∀ g v, f (σ.ρ g v) = pull π hst j g (f v) := by sorry
