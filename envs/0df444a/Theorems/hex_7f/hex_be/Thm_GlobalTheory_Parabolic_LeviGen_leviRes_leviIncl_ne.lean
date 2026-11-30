-- Prove2me | Theorems.hex_7f.hex_be.Thm_GlobalTheory_Parabolic_LeviGen_leviRes_leviIncl_ne
-- name    : GlobalTheory.Parabolic.LeviGen.leviRes_leviIncl_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:12:53.851741+00:00
-- url     : https://prove2.me/theorems/7fbe8867-c780-5a85-84d9-c488a394b78b
-- title:
--   Levi Gen: levi Res levi Incl ne
-- statement:
--   The Levi Gen construction uses the levi Res levi Incl ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviGeneratedCommutingBlockGL.lean#L65-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviGeneratedCommutingBlockGL.lean#L65-L72

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_68.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviGeneratedCommutingBlockGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Parabolic GlobalTheory.Parabolic.LeviGen
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.Parabolic GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism Matrix
variable {F : Type} [Field F] {r d d' : ℕ}

theorem GlobalTheory.Parabolic.LeviGen.leviRes_leviIncl_ne (b : Fin r → ℕ) {c c' : ℕ} (h : (block b c).card = d) (h' : (block b c').card = d')
    (hc : c' ≠ c) (g : GL (Fin d) F) : leviRes F b c' h' (leviIncl F b c h g) = 1 := by sorry
