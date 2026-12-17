-- Prove2me | Theorems.hex_a4.hex_9a.Thm_GlobalTheory_MiTop_puNZ_of_sDiag
-- name    : GlobalTheory.MiTop.puNZ_of_sDiag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:05:00.403483+00:00
-- url     : https://prove2.me/theorems/a49af1a3-8e03-53e4-a06f-c48d58a3ac9a
-- title:
--   Mi Top: pu NZ of s Diag
-- statement:
--   The Mi Top construction uses the pu NZ of s Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NonvanishingFromTruePack.lean#L48-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NonvanishingFromTruePack.lean#L48-L64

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
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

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

theorem GlobalTheory.MiTop.puNZ_of_sDiag {D : D7} (large₂ : SizeData₂ D) {C C' Cl Cg cb Cu cT CT : ℝ} (hC : 1 ≤ C) (hCG : C + 1 ≤ large₂.CGam) (hD : TrueD D)
    (hH : GlobalTheory.Core.Rk.HD D large₂.sc.L C' Cl Cg cb Cu cT CT) (hmu : ∀ u, RankMu D u) (hS : ∀ u, SDiag D u large₂.sc.L C) : PuNZ D := by sorry
