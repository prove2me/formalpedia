-- Prove2me | Theorems.hex_c2.hex_5a.Thm_GlobalTheory_CompanionTheory_CentralMult_finite_range_inter
-- name    : GlobalTheory.CompanionTheory.CentralMult.finite_range_inter
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:52:54.423791+00:00
-- url     : https://prove2.me/theorems/c25ade26-19df-53a5-a696-b2fb3aca8d97
-- title:
--   Central Mult: finite range inter
-- statement:
--   The Central Mult construction uses the finite range inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulInvEqOfCentral.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulInvEqOfCentral.lean#L15-L23

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Definitions.hex_c6.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulInvEqOfCentral
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CentralMult
variable {E : Type} [Field E] [NumberField E] {N : ℕ}

theorem GlobalTheory.CompanionTheory.CentralMult.finite_range_inter (C : Set (GA E N)) (hC : IsCompact C) :
    (C ∩ ((ratGL E N).range : Set (GA E N))).Finite := by sorry
