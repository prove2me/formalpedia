-- Prove2me | Theorems.hex_ca.hex_24.Thm_GlobalTheory_SymLevelMul_bvec_mem_flagS
-- name    : GlobalTheory.SymLevelMul.bvec_mem_flagS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:25:08.082768+00:00
-- url     : https://prove2.me/theorems/ca2478dd-b4b0-5996-966f-2fe2cb3dfaaa
-- title:
--   Sym Level Mul: bvec mem flag S
-- statement:
--   The Sym Level Mul construction uses the bvec mem flag S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L188-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L188-L200

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_17.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrime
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

theorem GlobalTheory.SymLevelMul.bvec_mem_flagS (hq : q ≠ 0) {k₀ rS n c s p : ℕ} (hk : k₀ ≤ n) (hp : p < n + c)
    (h : ¬ bd5 k₀ rS s ≤ symIdx k₀ rS p) : bvecG E q k₀ n c p ∈ flagS P q k₀ rS n c s := by sorry
