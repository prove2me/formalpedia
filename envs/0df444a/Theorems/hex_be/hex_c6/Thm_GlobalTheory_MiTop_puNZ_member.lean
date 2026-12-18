-- Prove2me | Theorems.hex_be.hex_c6.Thm_GlobalTheory_MiTop_puNZ_member
-- name    : GlobalTheory.MiTop.puNZ_member
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:10:06.441069+00:00
-- url     : https://prove2.me/theorems/bec69873-260b-53c9-8114-a2bfbd2285ae
-- title:
--   Mi Top: pu NZ member
-- statement:
--   The Mi Top construction uses the pu NZ member property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NonvanishingFromTruePack.lean#L71-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NonvanishingFromTruePack.lean#L71-L87

import Mathlib
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_61.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueDOfTruePack
import Definitions.hex_6b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamShareOfFreeT
import Definitions.hex_b1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamBigOfRamShare
import Definitions.hex_07.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HdNumbers
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiagCorollary
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPrimeWindow
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiveLeHalfKfk
import Definitions.hex_f1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinrankKerPuLeHsDev
import Definitions.hex_e5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConstantsExistForBundleStatement
import Definitions.hex_58.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DegreeHypothesisAllMembersStatement
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NonvanishingFromTruePack
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MiTop
open GlobalTheory.Core.Rk

theorem GlobalTheory.MiTop.puNZ_member : GlobalTheory.Core.Rk.RowDiag (fun D L C' => GlobalTheory.Core.Rk.IsScaleWithBoundedGamma D L C' ∧ ∀ u, GlobalTheory.Core.Rk.RankMu D u) → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (p : Bl.Prm hL), GlobalTheory.Fc.RowE (Bl.IsGoodE p.s) (Bl.IsLinked p) (fun _ _ _ _ b => TruePack (packB b)) → GlobalTheory.Fc.RowE (Bl.IsGoodE p.s) (Bl.IsLinked p) (fun _ D _ _ _ => GlobalTheory.MiTop.PuNZ D) := by sorry
