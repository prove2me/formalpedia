-- Prove2me | Theorems.hex_5e.hex_b4.Thm_GlobalTheory_FlatLine_ConstSec_coe_mulEquiv
-- name    : GlobalTheory.FlatLine.ConstSec.coe_mulEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:55:34.224097+00:00
-- url     : https://prove2.me/theorems/5eb47e2d-2575-539d-ae81-b62233caa03c
-- title:
--   Const Sec: coe mul Equiv
-- statement:
--   The Const Sec construction uses the coe mul Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemSuppOnIffIdemMulOfNatural.lean#L135-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemSuppOnIffIdemMulOfNatural.lean#L135-L136

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameLawsOfModuli
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatLine
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.AllWt
  Formalism.L2.Pj.CompSplitPfB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
open GlobalTheory.FlatLine.ConstSec
variable {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ} {Z : Comp Xo c} {la : Weight Dw}
  {δ : HeightOneSpectrum (𝓞 c.F) → ℝ} (s : ConstSec U x Z la δ)

theorem GlobalTheory.FlatLine.ConstSec.coe_mulEquiv (e : Ix Dw → ℤ) (f : (secZ Xo c e ⊓ suppOn Z : Submodule c.F (Rul Xo c))) :
    (s.mulEquiv e f : Rul Xo c) = f.1 * s.sig := by sorry

attribute [defeq] GlobalTheory.FlatLine.ConstSec.coe_mulEquiv
