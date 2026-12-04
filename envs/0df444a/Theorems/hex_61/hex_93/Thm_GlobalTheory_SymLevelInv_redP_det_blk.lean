-- Prove2me | Theorems.hex_61.hex_93.Thm_GlobalTheory_SymLevelInv_redP_det_blk
-- name    : GlobalTheory.SymLevelInv.redP_det_blk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:48:45.574786+00:00
-- url     : https://prove2.me/theorems/6193cdb1-2685-5e92-a620-49160740b51d
-- title:
--   Sym Level Inv: red P det blk
-- statement:
--   The Sym Level Inv construction uses the red P det blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharSymMulInvEqOne.lean#L307-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharSymMulInvEqOne.lean#L307-L320

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymLevelInv
open Loc LocE
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
variable {P q}

theorem GlobalTheory.SymLevelInv.redP_det_blk {k₀ rS r t n a : ℕ} (hn : a + t ≤ n)
    {g : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)} (hg : g ∈ JGsym P q k₀ rS r t n 0) (ex : ℕ → ℕ) :
    redP P (Matrix.det (Matrix.of fun s s' : Fin t =>
      entB q k₀ 0 n 0 n ex ex g.toLinearMap (a + s.1) (a + s'.1))) =
    Matrix.det (Matrix.of fun s s' : Fin t => redP P (mat g (a + s.1) (a + s'.1))) := by sorry
