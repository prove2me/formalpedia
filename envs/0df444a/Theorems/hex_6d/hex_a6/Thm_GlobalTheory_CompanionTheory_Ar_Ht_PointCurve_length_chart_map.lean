-- Prove2me | Theorems.hex_6d.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Ht_PointCurve_length_chart_map
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.PointCurve.length_chart_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T23:04:19.744185+00:00
-- url     : https://prove2.me/theorems/6da6a1b9-7503-5de6-bac2-7dcc9945c49c
-- title:
--   Point Curve: length chart map
-- statement:
--   The Point Curve construction uses the length chart map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NumberFieldPointHeight.lean#L100-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NumberFieldPointHeight.lean#L100-L111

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

theorem GlobalTheory.CompanionTheory.Ar.Ht.PointCurve.length_chart_map (e : ∀ k, ι k ≃ Fin (n k + 1)) (V : Ideal (MRing ι)) (c : ∀ k, ι k) :
    Module.length ℤ (MRing (blockIdx n) ⧸ (V.map (ren e) ⊔
        Ideal.span (Set.range fun k => (X ⟨k, e k (c k)⟩ : MRing (blockIdx n)) - 1))) =
      Module.length ℤ (MRing ι ⧸ (V ⊔ Ideal.span (Set.range fun k => (X ⟨k, c k⟩ : MRing ι) - 1))) := by sorry
