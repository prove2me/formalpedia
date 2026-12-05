-- Prove2me | Theorems.hex_6a.hex_10.Thm_GlobalTheory_T_compact_torus_group_measure_decomposition
-- name    : GlobalTheory.T.compact_torus_group_measure_decomposition
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:25:39.892527+00:00
-- url     : https://prove2.me/theorems/6a109cf2-038d-542f-a7c4-cf9fd58f2a6f
-- title:
--   T: compact torus group measure decomposition
-- statement:
--   The T construction uses the compact torus group measure decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusGroupMeasureDecompositionStatement.lean#L7-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusGroupMeasureDecompositionStatement.lean#L7-L25

import Mathlib
import Definitions.hex_dd.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusGroupMeasureDecomposition
import Mathlib
import Definitions.hex_05.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusGroupMeasureDecompositionStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_cf.hex_73.Thm_GlobalTheory_Orb_HasOrbInt_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compact_torus_group_measure_decomposition : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (T : Type) [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [SecondCountableTopology T]
    [T2Space T] [MeasurableSpace T] [BorelSpace T]
    (Q : Subgroup G) (κ : K →* G) (m : T →* G) (δ : T →* ℝ≥0) (μK : Measure K) (μT : Measure T),
    IsClosed (Q : Set G) → Continuous κ → Topology.IsClosedEmbedding m → Continuous δ → μK.IsHaarMeasure → μT.IsHaarMeasure →
    (∀ μ : Measure G, μ.IsHaarMeasure → μ.IsMulRightInvariant) →
    (∀ μ : Measure Q, μ.IsHaarMeasure → μ.IsMulRightInvariant) →
    ∀ hn : (∀ t, ∀ q ∈ Q, (m t)⁻¹ * q * m t ∈ Q),
    (∀ μ : Measure Q, μ.IsHaarMeasure → ∀ t, μ.map (fun q : Q => (⟨(m t)⁻¹ * q * m t, hn t q q.2⟩ : Q)) = δ t • μ) →
    (∀ t, m t ∈ Q → t = 1) →
    IsClosed {x : G | ∃ q ∈ Q, ∃ t, x = q * m t} →
    (∀ x : G, ∃ q ∈ Q, ∃ t k, x = q * (m t)⁻¹ * κ k) →
    ∀ f : G → ℂ, Continuous f → (∀ q ∈ Q, ∀ x, f (q * x) = f x) →
    (∀ g, Integrable (fun p : K × T => f ((m p.2)⁻¹ * κ p.1 * g) * ((δ p.2 : ℝ) : ℂ)) (μK.prod μT)) →
    ∀ g, ∫ k, ∫ t, f ((m t)⁻¹ * κ k * g) * ((δ t : ℝ) : ℂ) ∂μT ∂μK = ∫ k, ∫ t, f ((m t)⁻¹ * κ k) * ((δ t : ℝ) : ℂ) ∂μT ∂μK := by sorry
