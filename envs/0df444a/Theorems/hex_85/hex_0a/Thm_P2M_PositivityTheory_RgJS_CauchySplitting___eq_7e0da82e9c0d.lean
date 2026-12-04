-- Prove2me | Theorems.hex_85.hex_0a.Thm_P2M_PositivityTheory_RgJS_CauchySplitting___eq_7e0da82e9c0d
-- name    : P2M_PositivityTheory_RgJS_CauchySplitting___eq_7e0da82e9c0d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:46.360868+00:00
-- url     : https://prove2.me/theorems/850a410e-b3bd-5ed4-ab31-e8382fc2db50
-- title:
--   P2 M Positivity Theory Rg JS Cauchy Splitting   eq 7e0da82e9c0d: P2 M Positivity Theory Rg JS Cauchy Splitting   eq 7e0da82e9c0d
-- statement:
--   The P2 M Positivity Theory Rg JS Cauchy Splitting   eq 7e0da82e9c0d construction uses the P2 M Positivity Theory Rg JS Cauchy Splitting   eq 7e0da82e9c0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/CauchyLocalisation/PolyMulGaussianLeConst.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/CauchyLocalisation/PolyMulGaussianLeConst.lean#L16-L20

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_da.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLocalisation_PolyMulGaussianLeConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Classical
open PositivityTheory PositivityTheory.RgJS PositivityTheory.RgJS.CauchySplitting
variable {ι L : Type} [Zero L]

theorem P2M_PositivityTheory_RgJS_CauchySplitting___eq_7e0da82e9c0d (F : ι → L → ℂ) (h0 : ∀ w, F w 0 = 1) (l : ι →₀ L) (T : Finset ι) (hT : l.support ⊆ T) :
    Φ F l = ∏ w ∈ T, F w (l w) := by sorry

alias «PositivityTheory».«RgJS».«CauchySplitting».«Φ_eq» := P2M_PositivityTheory_RgJS_CauchySplitting___eq_7e0da82e9c0d
