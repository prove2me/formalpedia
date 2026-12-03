-- Prove2me | Theorems.hex_ac.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Ht_PointCurve_geoNum_map
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.PointCurve.geoNum_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T23:04:19.572846+00:00
-- url     : https://prove2.me/theorems/ac80dd46-364d-5833-964b-31a079ed0413
-- title:
--   Point Curve: geo Num map
-- statement:
--   The Point Curve construction uses the geo Num map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NumberFieldPointHeight.lean#L113-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NumberFieldPointHeight.lean#L113-L129

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_98.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightInvariantScaling
import Definitions.hex_36.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightAssemblyFinal
import Definitions.hex_37.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveRatSectionSum
import Definitions.hex_ce.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlZArithVar
import Definitions.hex_51.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_PNefOnFibresRelabel
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Definitions.hex_93.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NumberFieldPointHeight
import Theorems.hex_57.hex_84.Thm_P2M_GroundTheory_Heights__Heights_isPrime_map_ringEquiv_iff_9444e6a7af2b
import Theorems.hex_bc.hex_78.Thm_P2M_GroundTheory_Heights__Heights_length_int_quotient_map_5647412ff0d4
import Theorems.hex_64.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_length_localizedModule_quotient_map_06587b043cc3
import Theorems.hex_96.hex_89.Thm_P2M_GroundTheory_Heights__Heights_map_ringEquiv_injective_a552ea8108be
import Theorems.hex_4d.hex_77.Thm_P2M_GroundTheory_Heights__Heights_minimalPrimes_map_ringEquiv_b33fb8696bed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.PointCurve
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar.Small
open GroundTheory.Heights₂.Heights (Coord blockIdx Cone BlockNonzero coordField coordVec flatCone projPts orbitIdeal
  map_ringEquiv_injective mem_map_ringEquiv_iff minimalPrimes_map_ringEquiv isPrime_map_ringEquiv_iff
  length_int_quotient_map length_localizedModule_quotient_map)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {n : K → ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Ht.PointCurve.geoNum_map (e : ∀ k, ι k ≃ Fin (n k + 1)) (V : Ideal (MRing ι)) (hV : IsRelevant V)
    (hD : ∀ c c' : ∀ k, Fin (n k + 1), (∀ k, (X ⟨k, c k⟩ : MRing (blockIdx n)) ∉ V.map (ren e)) →
      (∀ k, (X ⟨k, c' k⟩ : MRing (blockIdx n)) ∉ V.map (ren e)) →
      Nonempty ((MRing (blockIdx n) ⧸ (V.map (ren e) ⊔
          Ideal.span (Set.range fun k => (X ⟨k, c k⟩ : MRing (blockIdx n)) - 1))) ≃+*
        (MRing (blockIdx n) ⧸ (V.map (ren e) ⊔
          Ideal.span (Set.range fun k => (X ⟨k, c' k⟩ : MRing (blockIdx n)) - 1)))))
    (b : Fin 0 → K → ℤ) (b' : Fin 0 → K → ℤ) :
    geoNum (ι := blockIdx n) 0 (V.map (ren e)) b' = geoNum 0 V b := by sorry
