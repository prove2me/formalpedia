-- Prove2me | Theorems.hex_8d.hex_2d.Thm_PositivityTheory_Xgn_A_pt_seq_lin_std_le_dual
-- name    : PositivityTheory.Xgn.A_pt_seq_lin.std_le_dual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:57:11.669967+00:00
-- url     : https://prove2.me/theorems/8d2db72d-405d-5b33-a6ff-99faaf229b27
-- title:
--   A pt seq lin: std le dual
-- statement:
--   The A pt seq lin construction uses the std le dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XPtSeqLin.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XPtSeqLin.lean#L18-L26

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_01.hex_9e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPtSeqLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_pt_seq_lin
variable {o C : Type} [CommRing o] [Field C] [Algebra o C]

theorem PositivityTheory.Xgn.A_pt_seq_lin.std_le_dual (R : Subalgebra o C) {m : ℕ} (L : AddSubgroup (Fin m → C))
    (h : L ≤ stdLat R _) : stdLat R _ ≤ dotDual R L := by sorry
