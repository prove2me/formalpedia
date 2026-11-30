-- Prove2me | Theorems.hex_d5.hex_4c.Thm_GlobalTheory_CompanionTheory_SW_Iwa_iwa_core
-- name    : GlobalTheory.CompanionTheory.SW.Iwa.iwa_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:04:04.838616+00:00
-- url     : https://prove2.me/theorems/d54c66a3-cc40-5e8a-b682-327b539f8210
-- title:
--   Iwa: iwa core
-- statement:
--   The Iwa construction uses the iwa core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HyperbolicUnitaryStabilizerCocompact.lean#L198-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HyperbolicUnitaryStabilizerCocompact.lean#L198-L235

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_1c.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicPrimitiveVectorCompactRescaleStatement
import Definitions.hex_12.hex_11.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramOrbitCompactRepresentativeStatement
import Definitions.hex_b7.hex_b5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HyperbolicAndBlockOneNondegenerateStatement
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_d8.hex_f3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HyperbolicUnitaryStabilizerCocompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Iwa
variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] {N : ℕ}

theorem GlobalTheory.CompanionTheory.SW.Iwa.iwa_core {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (s : K →+* K) (hsc : Continuous s) (hs : ∀ x, s (s x) = x) (L Li : Matrix (Fin N) (Fin N) K)
    (hL : ∀ i j, s (L j i) = L i j) (hLi : Li * L = 1) (half : K) (hh : s half = half)
    (h2 : 2 * half = 1) (act : H → (Fin N → K) → Fin N → K)
    (hmul : ∀ g k v, act (g * k) v = act g (act k v)) (hone : ∀ v, act 1 v = v)
    (hsmul : ∀ g (a : K) v, act g (a • v) = a • act g v)
    (hpres : ∀ g x y, hform s L (act g x) (act g y) = hform s L x y)
    (X : Fin 2 → Fin N → K) (hX : ∀ a b, hform s L (X a) (X b) = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) a b)
    (Ω : Set (Fin 1 → Fin N → K)) (hΩ : IsCompact Ω)
    (hprim : ∀ y : Fin 1 → Fin N → K, (∃ z : Fin N → K, z ⬝ᵥ y 0 = 1) →
      ∃ (a : Kˣ) (z : Fin 1 → Fin N → K), (a : K) • y ∈ Ω ∧ z ∈ Ω ∧ z 0 ⬝ᵥ ((a : K) • y) 0 = 1)
    (hproper : ∀ Ω₂ : Set (Fin 2 → Fin N → K), IsCompact Ω₂ → ∃ C : Set H, IsCompact C ∧ ∀ Y ∈ Ω₂,
      (∀ a b, hform s L (Y a) (Y b) = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) a b) →
        ∃ c ∈ C, ∀ i, act c (X i) = Y i) :
    ∃ C : Set H, IsCompact C ∧ ∀ h : H, ∃ c ∈ C, ∃ a : Kˣ, act (h * c⁻¹) (X 0) = (a : K) • X 0 := by sorry
