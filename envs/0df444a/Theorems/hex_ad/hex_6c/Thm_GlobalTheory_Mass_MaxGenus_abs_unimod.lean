-- Prove2me | Theorems.hex_ad.hex_6c.Thm_GlobalTheory_Mass_MaxGenus_abs_unimod
-- name    : GlobalTheory.Mass.MaxGenus.abs_unimod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:06:59.864889+00:00
-- url     : https://prove2.me/theorems/ad6ce929-e275-5685-a371-81da262241bc
-- title:
--   Max Genus: abs unimod
-- statement:
--   The Max Genus construction uses the abs unimod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemGenusIffMaximalIntegralHermitianLattice.lean#L50-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemGenusIffMaximalIntegralHermitianLattice.lean#L50-L95

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_de.hex_9f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_UnimodUnramUnique
import Definitions.hex_b1.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemHcompl
import Definitions.hex_7d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodulaStatement
import Definitions.hex_7a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMaximalIntegralHermitianLatticeOrthonormalStatement
import Definitions.hex_e7.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeLocalStructureDiscriminanStatement
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlaceStatement
import Definitions.hex_8f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeBadPrimesIffGramDetStatement
import Definitions.hex_9c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemGenusIffMaximalIntegralHermitianLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory IsDedekindDomain
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.MaxGenus
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

theorem GlobalTheory.Mass.MaxGenus.abs_unimod {h : V →ₗ⋆[K] V →ₗ[K] K} (hs : h.IsSymm) {Λ : AddSubgroup V} {A : Subring K}
    (hA : ∀ a ∈ A, star a ∈ A) (hΛ : ∀ a ∈ A, ∀ v ∈ Λ, a • v ∈ Λ) (hi : ∀ v ∈ Λ, ∀ w ∈ Λ, h v w ∈ A)
    {π c : K} {x : V} (πA : π ∈ A) (π0 : π ≠ 0) (πs : star π = π) (hx : x ∈ Λ) (a0 : h x x ≠ 0)
    (cA : c ∈ A) (c0 : c ≠ 0) (cN : (star c * c)⁻¹ ∈ A) (πa : π / h x x ∈ A)
    (hm : ∀ m ∈ Λ, h m x / π ∈ A) (hG : (star c * c * h x x + π) / π ^ 2 ∈ A)
    (hd : ∀ y, (∀ m ∈ Λ, h m y ∈ A) → ∃ r ∈ A, y - (r * (h x x)⁻¹) • x ∈ Λ) (z : V × K) :
    (∀ w : V × K, (π * w.2 ∈ A ∧ w.1 - (w.2 * c) • x ∈ Λ) → extForm h π w z ∈ A) ↔
      (π * z.2 ∈ A ∧ z.1 - (z.2 * c) • x ∈ Λ) := by sorry
