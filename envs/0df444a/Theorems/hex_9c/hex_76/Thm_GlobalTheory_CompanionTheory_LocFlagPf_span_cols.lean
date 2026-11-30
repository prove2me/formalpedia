-- Prove2me | Theorems.hex_9c.hex_76.Thm_GlobalTheory_CompanionTheory_LocFlagPf_span_cols
-- name    : GlobalTheory.CompanionTheory.LocFlagPf.span_cols
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:54:57.051845+00:00
-- url     : https://prove2.me/theorems/9c764c7b-3b56-57a9-bda3-4301000967ca
-- title:
--   Loc Flag Pf: span cols
-- statement:
--   The Loc Flag Pf construction uses the span cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L55-L59

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem GlobalTheory.CompanionTheory.LocFlagPf.span_cols {E : Type} [Field E] [NumberField E] {n : ℕ} (W : Submodule E (Fin n → E)) :
    W = Submodule.span E (Set.range fun j => (Module.finBasis E W j : Fin n → E)) := by sorry
