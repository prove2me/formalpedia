-- Prove2me | Theorems.hex_6d.hex_7b.Thm_GlobalTheory_UnitaryBC_SatEx_finiteDimensional_typeU
-- name    : GlobalTheory.UnitaryBC.SatEx.finiteDimensional_typeU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:44:43.138785+00:00
-- url     : https://prove2.me/theorems/6d7b345b-884e-5c1b-9b97-461fa63c5543
-- title:
--   Sat Ex: finite Dimensional type U
-- statement:
--   The Sat Ex construction uses the finite Dimensional type U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSatakeParameterDefiniteUnitaryInertPlace.lean#L176-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSatakeParameterDefiniteUnitaryInertPlace.lean#L176-L203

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {π : Submodule ℂ (UA E n → ℂ)} {w : HeightOneSpectrum (𝓞 E)} {H : Type} [Group H]

theorem GlobalTheory.UnitaryBC.SatEx.finiteDimensional_typeU [TopologicalSpace H] (hπ : IsAutRepU π) {j : H →* UA E n} {p : UA E n →* H}
    (hjf : ∀ h, j h ∈ finU E n) (hjc : Continuous j) (hpc : Continuous p)
    (hdec : ∀ x, cLoc w ((j (p x))⁻¹ * x) = 1) {L : Subgroup (finU E n)} (hL : IsOpen (L : Set (finU E n)))
    {C : Submodule ℂ (infU E n → ℂ)}
    (hfin : ∀ L : Subgroup (finU E n), IsOpen (L : Set (finU E n)) → FiniteDimensional ℂ (Submodule.span ℂ
      {ψ : UA E n → ℂ | (∀ γ ∈ ratU E n, ∀ g, ψ (γ * g) = ψ g) ∧ (∀ k ∈ L, ∀ g, ψ (g * (k : UA E n)) = ψ g) ∧
        ∀ g, (fun y : infU E n => ψ (g * (y : UA E n))) ∈ C}))
    (K' : Subgroup H) (hK' : IsOpen (K' : Set H)) :
    FiniteDimensional ℂ ↥(typeU π w L C ⊓ fixed (pull π hπ.stable j) K') := by sorry
