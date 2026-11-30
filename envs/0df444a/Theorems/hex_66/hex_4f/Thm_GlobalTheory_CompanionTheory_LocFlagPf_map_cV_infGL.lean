-- Prove2me | Theorems.hex_66.hex_4f.Thm_GlobalTheory_CompanionTheory_LocFlagPf_map_cV_infGL
-- name    : GlobalTheory.CompanionTheory.LocFlagPf.map_cV_infGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:03:04.406875+00:00
-- url     : https://prove2.me/theorems/664f5d78-7d95-5b42-877e-7a0c432fa8bd
-- title:
--   Loc Flag Pf: map c V inf GL
-- statement:
--   The Loc Flag Pf construction uses the map c V inf GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L142-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L142-L146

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

theorem GlobalTheory.CompanionTheory.LocFlagPf.map_cV_infGL (v : InfinitePlace E) (u : GL (Fin n) (GlobalTheory.CuspRep.Cinf E)) :
    GeneralLinearGroup.map (cV v) (GlobalTheory.CuspRep.infGL E n u) =
      GeneralLinearGroup.map (Pi.evalRingHom (fun _ : InfinitePlace E => ℂ) v) u := by sorry
