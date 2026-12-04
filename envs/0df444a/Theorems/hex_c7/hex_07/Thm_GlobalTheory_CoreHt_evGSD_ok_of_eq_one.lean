-- Prove2me | Theorems.hex_c7.hex_07.Thm_GlobalTheory_CoreHt_evGSD_ok_of_eq_one
-- name    : GlobalTheory.CoreHt.evGSD_ok_of_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:21:13.371837+00:00
-- url     : https://prove2.me/theorems/c707d4ea-ef28-5150-9765-0c6f232d7f4d
-- title:
--   Core Ht: ev GSD ok of eq one
-- statement:
--   The Core Ht construction uses the ev GSD ok of eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EvGSDOkOfEqOne.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EvGSDOkOfEqOne.lean#L14-L20

import Mathlib
import Definitions.hex_2e.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightWith
import Definitions.hex_e2.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SlopeStep
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EvGSDOkOfEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoreHt
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds

theorem GlobalTheory.CoreHt.evGSD_ok_of_eq_one : ∀ (X : Fields) [IsTotallyComplex X.K] (hX : X.Ok) (Pr : Primes X) (R : Ranks)
    (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (Sg : Set ℕ) (mu : Tup X.F X.E X.K Sg)
    (P : LevFam X.E X.K R.r Pr.vGs) (u : Pr.Word), Pr.Ok → mu = 1 → (evGSD W Ch sel mu P u).Ok := by sorry
