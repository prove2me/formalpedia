-- Prove2me | Theorems.hex_d2.hex_30.Thm_GlobalTheory_CuspSubspace_exists_mult_bound
-- name    : GlobalTheory.CuspSubspace.exists_mult_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:39:18.953633+00:00
-- url     : https://prove2.me/theorems/d230681e-e441-539d-8a44-ac9a002751dc
-- title:
--   Cusp Subspace: exists mult bound
-- statement:
--   The Cusp Subspace construction uses the exists mult bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CuspidalSubspaceClosedRightTranslationStable.lean#L48-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CuspidalSubspaceClosedRightTranslationStable.lean#L48-L74

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_79.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomainStatement
import Definitions.hex_3d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariantStatement
import Definitions.hex_86.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadicalStatement
import Definitions.hex_e2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AestronglyMeasurableCompRep
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CuspidalSubspaceClosedRightTranslationStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology Pointwise
open GlobalTheory GlobalTheory.CuspSubspace
open GlobalTheory.RightRegFund
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
variable {Γ : Subgroup G} [Countable Γ] {D : Set G} {r : G → G}
omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] [Countable Γ]

theorem GlobalTheory.CuspSubspace.exists_mult_bound {C : Set G} (hC : ((C * C⁻¹) ∩ (Γ : Set G)).Finite) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ x : G, ∑' γ : Γ, C.indicator (fun _ => (1 : ℝ≥0∞)) ((γ : G) * x) ≤ M := by sorry
