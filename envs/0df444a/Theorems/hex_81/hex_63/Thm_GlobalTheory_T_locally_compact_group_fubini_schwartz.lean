-- Prove2me | Theorems.hex_81.hex_63.Thm_GlobalTheory_T_locally_compact_group_fubini_schwartz
-- name    : GlobalTheory.T.locally_compact_group_fubini_schwartz
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:23.302022+00:00
-- url     : https://prove2.me/theorems/8163f51b-1b11-5bc0-9d4d-0a37edfba067
-- title:
--   T: locally compact group fubini schwartz
-- statement:
--   The T construction uses the locally compact group fubini schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyCompactGroupFubiniSchwartzStatement.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyCompactGroupFubiniSchwartzStatement.lean#L15-L24

import Mathlib
import Definitions.hex_59.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyCompactGroupFubiniSchwartz
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_ab.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyCompactGroupFubiniSchwartzStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.locally_compact_group_fubini_schwartz : ∀ {G V Z : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [LocallyCompactSpace V] [SecondCountableTopology V] [T2Space V] [MeasurableSpace V] [BorelSpace V]
  [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z] [LocallyCompactSpace Z] [SecondCountableTopology Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
  (νV : Measure V) (νZ : Measure Z), νV.IsAddHaarMeasure → νZ.IsAddHaarMeasure →
  ∀ (Φ : G ≃ₜ V × Z) (β : V → V → Z), Continuous (Function.uncurry β) →
  (∀ u v, Φ (u * v) = ((Φ u).1 + (Φ v).1, (Φ u).2 + (Φ v).2 + β (Φ u).1 (Φ v).1)) →
  ∀ (f : G → G) (A : V ≃ₜ V) (C : Z ≃ₜ Z) (a c : ENNReal), a ≠ ⊤ → c ≠ ⊤ → νV.map A = a • νV → νZ.map C = c • νZ →
  (∀ u, Φ (f u) = (A (Φ u).1, C (Φ u).2)) →
  ∀ μ : Measure G, μ.IsHaarMeasure → ∀ S : Set G, μ (f ⁻¹' S) = a * c * μ S := by sorry
