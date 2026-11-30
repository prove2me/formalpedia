-- Prove2me | Theorems.hex_90.hex_98.Thm_GlobalTheory_CombMinor_cMat_range
-- name    : GlobalTheory.CombMinor.cMat_range
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T11:15:00.41723+00:00
-- url     : https://prove2.me/theorems/9098cc10-f145-4f0f-9d6a-8034a1484fa2
-- title:
--   Comb Minor: c Mat range
-- statement:
--   The Comb Minor construction uses the c Mat range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ProdDetMemHaO.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ProdDetMemHaO.lean#L38-L43

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeMin
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical MvPolynomial Formalism.L2.Pj Formalism.L2.Pj.Crude
open GlobalTheory GlobalTheory.CombMinor
variable {Ty : Type} {r : Ty → ℕ} {n : ℕ} {k : Type} [Field k]

theorem GlobalTheory.CombMinor.cMat_range (O : Subring k) (τ : Ty) (s : ℕ) (hs : s ≤ r τ) (B : Fin s → Fin n → k)
    (h : ∀ ρ b, B ρ b ∈ O) :
    (cMat τ s hs B).det ∈ (MvPolynomial.map (σ := Letter Ty r n) O.subtype).range := by sorry
