-- Prove2me | Theorems.hex_4c.hex_e4.Thm_GlobalTheory_UCls_Det_exists_idem
-- name    : GlobalTheory.UCls.Det.exists_idem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:49:22.593298+00:00
-- url     : https://prove2.me/theorems/4ce4ab7a-ea23-4dac-b191-38c1668c2bcc
-- title:
--   Det: exists idem
-- statement:
--   The Det construction uses the exists idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisAutMemAdelicCompletionIntegral.lean#L315-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisAutMemAdelicCompletionIntegral.lean#L315-L331

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Det
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.UCls.Det.exists_idem {ι T : Type} [Fintype T] [DecidableEq T] (O : ι → Type) [∀ v, CommRing (O v)]
    (f : T → ∀ v, O v) (hf : ∀ v, ∃ m, IsUnit (f m v)) :
    ∃ (ε : T → ∀ v, O v) (u : ∀ v, O v), (∀ m m', ε m * ε m' = if m = m' then ε m else 0) ∧
      u * ∑ m, ε m * f m = 1 := by sorry
