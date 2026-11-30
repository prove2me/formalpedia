-- Prove2me | Theorems.hex_49.hex_e7.Thm_PositivityTheory_Rg_Sw_HSt_CKC_det_phiF_slit
-- name    : PositivityTheory.Rg.Sw.HSt.CKC.det_phiF_slit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:28:42.754727+00:00
-- url     : https://prove2.me/theorems/49e78c9b-2112-5f5d-9c91-ae55b9d71bea
-- title:
--   CKC: det phi F slit
-- statement:
--   The CKC construction uses the det phi F slit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/FderivDeterminantPowerColumnNeg.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/FderivDeterminantPowerColumnNeg.lean#L32-L33

import Mathlib
import Definitions.hex_f1.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_CayleyK
import Definitions.hex_05.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CruxSt
import Definitions.hex_05.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FderivDeterminantPowerColumnNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CKC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.LVs.CK
variable {N : ℕ}

theorem PositivityTheory.Rg.Sw.HSt.CKC.det_phiF_slit (X : Matrix (Fin N) (Fin (N + 1)) ℂ) (hX : (1 + piF X).det ∈ Complex.slitPlane) :
    (1 + phiF X).det ∈ Complex.slitPlane := by sorry
