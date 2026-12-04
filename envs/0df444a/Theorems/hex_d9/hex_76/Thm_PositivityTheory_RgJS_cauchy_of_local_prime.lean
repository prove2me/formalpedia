-- Prove2me | Theorems.hex_d9.hex_76.Thm_PositivityTheory_RgJS_cauchy_of_local_prime
-- name    : PositivityTheory.RgJS.cauchy_of_local_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:03:20.624513+00:00
-- url     : https://prove2.me/theorems/d97633a1-aff5-50c8-aa66-8cefba82abe8
-- title:
--   Rg JS: cauchy of local prime
-- statement:
--   The Rg JS construction uses the cauchy of local prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/CauchyLocalisation/PolyMulGaussianLeConst.lean#L172-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/CauchyLocalisation/PolyMulGaussianLeConst.lean#L172-L201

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
open PositivityTheory PositivityTheory.RgJS
open CauchySplitting

theorem PositivityTheory.RgJS.cauchy_of_local_prime : CauchyLoc → PrimeOff → CAUCHY := by sorry
