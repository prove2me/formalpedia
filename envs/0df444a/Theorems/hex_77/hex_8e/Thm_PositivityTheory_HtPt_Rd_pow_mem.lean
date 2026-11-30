-- Prove2me | Theorems.hex_77.hex_8e.Thm_PositivityTheory_HtPt_Rd_pow_mem
-- name    : PositivityTheory.HtPt.Rd.pow_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:43:18.637224+00:00
-- url     : https://prove2.me/theorems/778e03a4-6a2d-46aa-ab90-224da29aa759
-- title:
--   Rd: pow mem
-- statement:
--   The Rd construction uses the pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PowCongr.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PowCongr.lean#L64-L69

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c1.hex_dc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PowCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rd
variable {C : Type} [Field C] {v : Valuation C NNReal} {R : Type} [CommRing R] [Algebra R C]

theorem PositivityTheory.HtPt.Rd.pow_mem {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]
    (AA : HopfOrder (C := C) R N) {g : N → C} (hg : g ∈ AA.carrier) (k : ℕ) :
    g ^ k ∈ AA.carrier := by sorry
