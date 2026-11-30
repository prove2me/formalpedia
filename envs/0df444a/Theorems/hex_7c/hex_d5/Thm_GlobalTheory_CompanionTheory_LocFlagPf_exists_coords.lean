-- Prove2me | Theorems.hex_7c.hex_d5.Thm_GlobalTheory_CompanionTheory_LocFlagPf_exists_coords
-- name    : GlobalTheory.CompanionTheory.LocFlagPf.exists_coords
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:03:08.545158+00:00
-- url     : https://prove2.me/theorems/7cd5744f-4107-5e30-b48f-bf71e4a3bec4
-- title:
--   Loc Flag Pf: exists coords
-- statement:
--   The Loc Flag Pf construction uses the exists coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L221-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L221-L229

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocFlagPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n k : ℕ}

theorem GlobalTheory.CompanionTheory.LocFlagPf.exists_coords (v : InfinitePlace E) (W : Submodule E (Fin n → E)) (z : Fin n → ℂ) (hz : z ∈ locSub v W) :
    ∃ c, z = (basisMat W).map v.embedding *ᵥ c := by sorry
