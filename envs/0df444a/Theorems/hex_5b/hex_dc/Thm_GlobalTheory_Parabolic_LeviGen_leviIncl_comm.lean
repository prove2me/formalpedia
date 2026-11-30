-- Prove2me | Theorems.hex_5b.hex_dc.Thm_GlobalTheory_Parabolic_LeviGen_leviIncl_comm
-- name    : GlobalTheory.Parabolic.LeviGen.leviIncl_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:14:36.359145+00:00
-- url     : https://prove2.me/theorems/5bdc4c32-ad2d-5bba-8590-8d3a84266641
-- title:
--   Levi Gen: levi Incl comm
-- statement:
--   The Levi Gen construction uses the levi Incl comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviGeneratedCommutingBlockGL.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviGeneratedCommutingBlockGL.lean#L74-L79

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

theorem GlobalTheory.Parabolic.LeviGen.leviIncl_comm (b : Fin r → ℕ) {c c' : ℕ} (h : (block b c).card = d) (h' : (block b c').card = d')
    (hc : c ≠ c') (g : GL (Fin d) F) (g' : GL (Fin d') F) :
    Commute (leviIncl F b c h g) (leviIncl F b c' h' g') := by sorry
