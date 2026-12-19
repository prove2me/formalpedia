-- Prove2me | Theorems.hex_84.hex_75.Thm_GlobalTheory_HeightCounting_SerMove_frat_delAt_heq
-- name    : GlobalTheory.HeightCounting.SerMove.frat_delAt_heq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T23:47:03.497776+00:00
-- url     : https://prove2.me/theorems/8475a566-18b0-5c73-9985-921a0c3572eb
-- title:
--   Ser Move: frat del At heq
-- statement:
--   The Ser Move construction uses the frat del At heq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinkedConstructionStatesCharactersAgree.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinkedConstructionStatesCharactersAgree.lean#L16-L26

import Mathlib
import Definitions.hex_32.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealMoveOfParts
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftCharactersAgreeOverEnlargedBase
import Definitions.hex_e7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedConstructionStatesCharactersAgree
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
open GlobalTheory.HeightCounting.SerMove
open GlobalTheory.Mem.R3.Tr GlobalTheory.Mem.R3.Rw.LevExt
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerMove

theorem GlobalTheory.HeightCounting.SerMove.frat_delAt_heq {B B' : Base} {C : Cols B} {C' : Cols B'} {a : Late B C} {a' : Late B' C'} (hP : B'.toPre = B.toPre)
    {f : Top.Fr B.toPre} {f' : Top.Fr B'.toPre} (hf : HEq f' f) (l : ℕ) :
    HEq ((Top.Fr.at a'.st f').delAt l) ((Top.Fr.at a.st f).delAt l) := by sorry
