-- Prove2me | Theorems.hex_66.hex_bf.Thm_GlobalTheory_SymLevelMul_entB_mul
-- name    : GlobalTheory.SymLevelMul.entB_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:29:38.008912+00:00
-- url     : https://prove2.me/theorems/66bf8de0-651d-51ae-85f5-70c1e930adb8
-- title:
--   Sym Level Mul: ent B mul
-- statement:
--   The Sym Level Mul construction uses the ent B mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L162-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L162-L170

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_17.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrime
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
open GlobalTheory GlobalTheory.SymLevelMul
open Loc LocE GlobalTheory.SymLevelInv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
omit [StarRing E]

theorem GlobalTheory.SymLevelMul.entB_mul (hq : q ≠ 0) {k₀ n c : ℕ} (hk : k₀ ≤ n) (g g' : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) (p p' : ℕ) :
    entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) (g * g').toLinearMap p p' =
      ∑ l ∈ Finset.range (n + c), entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) g.toLinearMap p l *
        entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) g'.toLinearMap l p' := by sorry
