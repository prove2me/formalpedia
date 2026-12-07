-- Prove2me | Theorems.hex_7a.hex_9d.Thm_UpperTheory_mem_nhds_one_of_congruence_latticeOrder
-- name    : UpperTheory.mem_nhds_one_of_congruence_latticeOrder
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:03:51.458087+00:00
-- url     : https://prove2.me/theorems/7a9da460-0da7-58a9-b6a0-0cf05d41d3af
-- title:
--   Upper Theory: mem nhds one of congruence lattice Order
-- statement:
--   The Upper Theory construction uses the mem nhds one of congruence lattice Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/MemNhdsOneOfCongruenceLatticeOrder.lean#L235-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/MemNhdsOneOfCongruenceLatticeOrder.lean#L235-L244

import Definitions.hex_1b.hex_65.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_BumpLat
import Definitions.hex_70.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_NearUnits
import Definitions.hex_4a.hex_f9.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_ExistsSmallSubgroups
import Definitions.hex_64.hex_31.Def_Development_AutomorphicArithmetic_AdelicQuotients_MemNhdsOneOfCongruenceLatticeOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels UpperTheory.TP.BA
noncomputable section

theorem UpperTheory.mem_nhds_one_of_congruence_latticeOrder :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (X : Spc F E n) (v : Pl F) (b c : Matrix (Fin n) (Fin n) (AE F E)), IsFr X v b c → ∀ ϖ : Fv F v, ϖ ≠ 0 → Valued.v ϖ < 1 →
      (∀ U ∈ 𝓝 (1 : UA σ X.J), ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ g ∈ UAt σ X (evFin F v),
        (∃ a ∈ abelian₂ (E := E) v b c, mat g - 1 = sg v (ϖ ^ k) • a) → (∃ a ∈ abelian₂ (E := E) v b c, mat g⁻¹ - 1 = sg v (ϖ ^ k) • a) → g ∈ U) ∧
      ∀ k : ℕ, ∃ O : Set (UA σ X.J), IsOpen O ∧ 1 ∈ O ∧ ∀ g ∈ UAt σ X (evFin F v), g ∈ O →
        (∃ a ∈ abelian₂ (E := E) v b c, mat g - 1 = sg v (ϖ ^ k) • a) ∧ ∃ a ∈ abelian₂ (E := E) v b c, mat g⁻¹ - 1 = sg v (ϖ ^ k) • a := by sorry
