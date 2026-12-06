-- Prove2me | Theorems.hex_a8.hex_10.Thm_GlobalTheory_T_flatSection_ne_zero_at_numberField_point
-- name    : GlobalTheory.T.flatSection_ne_zero_at_numberField_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:00:06.025572+00:00
-- url     : https://prove2.me/theorems/a8100052-16ed-5bed-b6f2-5a50388f2836
-- title:
--   T: flat Section ne zero at number Field point
-- statement:
--   The T construction uses the flat Section ne zero at number Field point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatSectionNeZeroAtNumberFieldPointStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatSectionNeZeroAtNumberFieldPointStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionNeZeroAtNumberFieldPoint
import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_71.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionNeZeroAtNumberFieldPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flatSection_ne_zero_at_numberField_point : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ), Laws U x → ∀ (Z : Comp Xo c) (τ : Psi H) (s : ArchSec U x Z (flatWt Dw τ)) (K : Type) [Field K] [NumberField K] [Algebra c.F K] (y : FrPt Xo c K), LiesOn Z y → evR Xo c s.sig y ≠ 0 := by sorry
