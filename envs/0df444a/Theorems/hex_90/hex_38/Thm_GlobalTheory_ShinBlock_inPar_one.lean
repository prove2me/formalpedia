-- Prove2me | Theorems.hex_90.hex_38.Thm_GlobalTheory_ShinBlock_inPar_one
-- name    : GlobalTheory.ShinBlock.inPar_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:12:51.350712+00:00
-- url     : https://prove2.me/theorems/9038db4c-eb41-5a1f-a255-c6d4ffbd70da
-- title:
--   Shin Block: in Par one
-- statement:
--   The Shin Block construction uses the in Par one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTwistedNormGLDiagonalBlocks.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTwistedNormGLDiagonalBlocks.lean#L38-L41

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_c2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLDiagonalBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ShinBlock
open GlobalTheory.Shin
variable {K : Type} [Field K]

theorem GlobalTheory.ShinBlock.inPar_one {a n : ℕ} : InPar a (1 : GL (Fin n) K) := by sorry
