-- Prove2me | Theorems.hex_68.hex_8d.Thm_GlobalTheory_FockHol_entryDiff_mulSingle
-- name    : GlobalTheory.FockHol.entryDiff_mulSingle
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:48:54.308958+00:00
-- url     : https://prove2.me/theorems/688d1b93-9290-5ee7-b89d-8ec969f95798
-- title:
--   Fock Hol: entry Diff mul Single
-- statement:
--   The Fock Hol construction uses the entry Diff mul Single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockActionsIsHolomorphicProductKRepFamily.lean#L157-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockActionsIsHolomorphicProductKRepFamily.lean#L157-L165

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjointStatement
import Definitions.hex_d6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockActionsIsHolomorphicProductKRepFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockHol
open Matrix
open GlobalTheory.Dec GlobalTheory.JointHarm Formalism.REAL
variable {m : ℕ} {ε : Fin m → Bool}

theorem GlobalTheory.FockHol.entryDiff_mulSingle {ι : Type} [DecidableEq ι] (τ τ' : ι) (z : Fin m → Fin m → ℂ) :
    EntryDiff (fun g : Fin m → Fin m → ℂ => (Pi.mulSingle τ (Matrix.of g) : ι → Matrix (Fin m) (Fin m) ℂ) τ') z := by sorry
