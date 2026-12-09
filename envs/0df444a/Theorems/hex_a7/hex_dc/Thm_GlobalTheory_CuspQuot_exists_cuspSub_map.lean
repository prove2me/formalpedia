-- Prove2me | Theorems.hex_a7.hex_dc.Thm_GlobalTheory_CuspQuot_exists_cuspSub_map
-- name    : GlobalTheory.CuspQuot.exists_cuspSub_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:04:15.641556+00:00
-- url     : https://prove2.me/theorems/a7dc69db-73f9-5103-bf75-6561748d6587
-- title:
--   Cusp Quot: exists cusp Sub map
-- statement:
--   The Cusp Quot construction uses the exists cusp Sub map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCuspImageOfSplitInvariant.lean#L106-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCuspImageOfSplitInvariant.lean#L106-L112

import Mathlib
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChiDetSplitCentre
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_50.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCuspImageOfSplitInvariant
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CuspQuot
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

theorem GlobalTheory.CuspQuot.exists_cuspSub_map : GlobalTheory.Published.CuspidalSpectrumGL →
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (d : ℕ) (f : GlobalTheory.CuspRep.Sm E d),
    GlobalTheory.CuspRep.IsCuspForm f → f ≠ 0 →
    ∃ (W : Submodule ℂ (GlobalTheory.CuspRep.Sm E d)) (τ : GlobalTheory.CuspRep.CuspSub E d) (p : GlobalTheory.CuspRep.Sm E d →ₗ[ℂ] τ.V),
      f ∈ W ∧ GlobalTheory.CuspRep.IsStable W ∧ p f ≠ 0 ∧
      ∀ (o : GlobalTheory.CuspRep.Op E d), ∀ g ∈ W, p (GlobalTheory.CuspRep.act o g) = τ.op o (p g) := by sorry
