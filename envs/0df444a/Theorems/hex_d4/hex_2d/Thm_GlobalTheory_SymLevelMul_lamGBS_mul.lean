-- Prove2me | Theorems.hex_d4.hex_2d.Thm_GlobalTheory_SymLevelMul_lamGBS_mul
-- name    : GlobalTheory.SymLevelMul.lamGBS_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:29:43.593006+00:00
-- url     : https://prove2.me/theorems/d42da11c-295d-5553-ae81-aa1aeaf0c9d3
-- title:
--   Sym Level Mul: lam GBS mul
-- statement:
--   The Sym Level Mul construction uses the lam GBS mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L235-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L235-L297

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

theorem GlobalTheory.SymLevelMul.lamGBS_mul {K : Type} [Field K] (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
    {k₀ rS r t j n c : ℕ} (hk : k₀ ≤ n) (hr : k₀ + rS < r) (hn : r + j * t ≤ n + c)
    {g g' : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hg : g ∈ JGsym P (qOf P) k₀ rS r t n c)
    (hg' : g' ∈ JGsym P (qOf P) k₀ rS r t n c) :
    lamGBS (qOf P) ψ₀ χ k₀ r t j n c (g * g').toLinearMap =
      lamGBS (qOf P) ψ₀ χ k₀ r t j n c g.toLinearMap * lamGBS (qOf P) ψ₀ χ k₀ r t j n c g'.toLinearMap := by sorry
