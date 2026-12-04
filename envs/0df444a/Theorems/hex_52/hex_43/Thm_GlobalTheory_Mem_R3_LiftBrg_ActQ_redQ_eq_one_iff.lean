-- Prove2me | Theorems.hex_52.hex_43.Thm_GlobalTheory_Mem_R3_LiftBrg_ActQ_redQ_eq_one_iff
-- name    : GlobalTheory.Mem.R3.LiftBrg.ActQ.redQ_eq_one_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:10:08.285085+00:00
-- url     : https://prove2.me/theorems/524386fd-4a6c-5a3a-9e13-b020177e8ab1
-- title:
--   Act Q: red Q eq one iff
-- statement:
--   The Act Q construction uses the red Q eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemParLevOfQ.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemParLevOfQ.lean#L54-L62

import Mathlib
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_4a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemParLevOfQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LiftBrg GlobalTheory.Mem.R3.LiftBrg.ActQ
variable (X : Stages) {px : PreX X.B.toPre} (I : Col2.ColIn X.B px) (U : Set I.ι)
  (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U))

theorem GlobalTheory.Mem.R3.LiftBrg.ActQ.redQ_eq_one_iff (eG : Gc X.B px ≃* G0 L.Pg X.toD7.R.r) (i : Fin X.toD7.R.m) (t : TupU I U)
    (q : (levEnv (Vc X.toD7 i) (L.βV i) (L.datVt i t)).Q) :
    redQ X I U L eG i t q = 1 ↔ (q : Bridge.Gf (Vc X.toD7 i)) ∈ (levEnv (Vc X.toD7 i) (L.βV i) (L.datVt i t)).J := by sorry
