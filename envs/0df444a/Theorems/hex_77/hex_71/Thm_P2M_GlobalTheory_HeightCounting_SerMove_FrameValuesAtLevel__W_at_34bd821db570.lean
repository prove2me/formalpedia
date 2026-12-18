-- Prove2me | Theorems.hex_77.hex_71.Thm_P2M_GlobalTheory_HeightCounting_SerMove_FrameValuesAtLevel__W_at_34bd821db570
-- name    : P2M_GlobalTheory_HeightCounting_SerMove_FrameValuesAtLevel__W_at_34bd821db570
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T10:24:35.73056+00:00
-- url     : https://prove2.me/theorems/77710ef2-ed76-5f55-be6b-68e0c19e7a63
-- title:
--   P2 M Global Theory Height Counting Ser Move Frame Values At Level  W at 34bd821db570: P2 M Global Theory Height Counting Ser Move Frame Values At Level  W at 34bd821db570
-- statement:
--   The P2 M Global Theory Height Counting Ser Move Frame Values At Level  W at 34bd821db570 construction uses the P2 M Global Theory Height Counting Ser Move Frame Values At Level  W at 34bd821db570 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinkedStatesFramesLatticesModelsAgree.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinkedStatesFramesLatticesModelsAgree.lean#L29-L37

import Mathlib
import Definitions.hex_32.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealMoveOfParts
import Definitions.hex_de.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesFramesLatticesModelsAgree
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX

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
open GlobalTheory.Mem.R3.Tr
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerMove GlobalTheory.HeightCounting.SerMove.FrameValuesAtLevel
variable {B B' : Base} {f : Top.Fr B.toPre} {f' : Top.Fr B'.toPre} {T : TwDat B} {T' : TwDat B'} {w : ColW B f T} {w' : ColW B' f' T'}
  {Z : w.Lt} {Z' : w'.Lt} {hX : B.fields.Ok} {hX' : B'.fields.Ok} {Wt : Set B.places.Pl} {Wt' : Set B'.places.Pl}
  {z : Dat (w.st Z) w.I hX T Wt} {z' : Dat (w'.st Z') w'.I hX' T' Wt'}
set_option maxHeartbeats 4000000

theorem P2M_GlobalTheory_HeightCounting_SerMove_FrameValuesAtLevel__W_at_34bd821db570 (q : B'.toPre = B.toPre) (hx : ExtN z z') (i : Fin (w.st Z).toD7.R.m) (i' : Fin (w'.st Z').toD7.R.m) (hi : (i : ℕ) = i') :
    HEq (z.R.ΛW i) (z'.R.ΛW i') := by sorry

alias «GlobalTheory».«HeightCounting».«SerMove».«FrameValuesAtLevel».«ΛW_at» := P2M_GlobalTheory_HeightCounting_SerMove_FrameValuesAtLevel__W_at_34bd821db570
