-- Prove2me | Theorems.hex_5a.hex_a8.Thm_GlobalTheory_UnitaryCharpolyRootNorm_norm_root_charpoly
-- name    : GlobalTheory.UnitaryCharpolyRootNorm.norm_root_charpoly
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:56.915645+00:00
-- url     : https://prove2.me/theorems/5aa8a4e7-3ab3-583b-b4b6-18847b71cd81
-- title:
--   Unitary Charpoly Root Norm: norm root charpoly
-- statement:
--   The Unitary Charpoly Root Norm construction uses the norm root charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRootOfUnitary.lean#L31-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRootOfUnitary.lean#L31-L46

import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_87.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRootOfUnitary
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnitaryCharpolyRootNorm
open Matrix NumberField

theorem GlobalTheory.UnitaryCharpolyRootNorm.norm_root_charpoly {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (γ : GlobalTheory.BCT.UE E n)
    (τ : E →+* ℂ) :
    ∀ z ∈ (Polynomial.map τ (Matrix.charpoly ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E))).roots,
      ‖z‖ = (1 : ℝ) := by sorry
