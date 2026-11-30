-- Prove2me | Theorems.hex_9b.hex_45.Thm_GlobalTheory_PrinTwo_exists_smul_elemDiff_mem_of_radial
-- name    : GlobalTheory.PrinTwo.exists_smul_elemDiff_mem_of_radial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:55:50.641823+00:00
-- url     : https://prove2.me/theorems/9b455af2-d765-4757-9de7-e21e0200d99f
-- title:
--   Prin Two: exists smul elem Diff mem of radial
-- statement:
--   The Prin Two construction uses the exists smul elem Diff mem of radial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RadialElementDifferenceExists.lean#L60-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RadialElementDifferenceExists.lean#L60-L157

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RadialElementDifferenceExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory.PrinTwo.TransStable

theorem GlobalTheory.PrinTwo.exists_smul_elemDiff_mem_of_radial : ∀ (k : Type) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] (W : Submodule ℂ (k → ℂ)),
    (∀ Φ ∈ W, ∀ y : k, (fun x => Φ (x + y)) ∈ W) → ∀ R ∈ W, GlobalTheory.PrinTwo.IsLC R → GlobalTheory.PrinTwo.IsCS R →
    R 0 ≠ 0 → (∀ (u : kˣ) (x : k), ValuativeRel.valuation k (u : k) = 1 → R (u * x) = R x) →
    ∃ (y : k) (r : kˣ) (c : ℂ), c ≠ 0 ∧ ValuativeRel.valuation k (r : k) < ValuativeRel.valuation k y ∧
      c • GlobalTheory.PrinTwo.elemDiff 0 y r ∈ W := by sorry
