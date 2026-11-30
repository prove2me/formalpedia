-- Prove2me | Theorems.hex_b3.hex_8a.Thm_GlobalTheory_CompanionTheory_EisTF_val_eq_one_of_mul_eq
-- name    : GlobalTheory.CompanionTheory.EisTF.val_eq_one_of_mul_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:01:35.700268+00:00
-- url     : https://prove2.me/theorems/b38a0f93-3004-5f53-94b1-103a150cec62
-- title:
--   Eis TF: val eq one of mul eq
-- statement:
--   The Eis TF construction uses the val eq one of mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValEqOneOfMulEq.lean#L11-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValEqOneOfMulEq.lean#L11-L34

import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_f5.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValEqOneOfMulEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTF
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global

theorem GlobalTheory.CompanionTheory.EisTF.val_eq_one_of_mul_eq {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation F Γ) {a b u u' m mi y : F} (ha : w a ≤ 1) (hb : w b ≤ 1) (hu : w u ≤ 1)
    (hu' : w u' ≤ 1) (huu : u * u' = 1) (hy : w y ≤ 1) (hm : m * mi = 1) (hmi : 1 < w mi)
    (h : a * b - u = m * y) : w a = 1 := by sorry
