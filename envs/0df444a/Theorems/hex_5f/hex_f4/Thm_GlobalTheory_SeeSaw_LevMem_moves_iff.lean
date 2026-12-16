-- Prove2me | Theorems.hex_5f.hex_f4.Thm_GlobalTheory_SeeSaw_LevMem_moves_iff
-- name    : GlobalTheory.SeeSaw.LevMem.moves_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-11T05:39:42.263286+00:00
-- url     : https://prove2.me/theorems/5ff49a3c-9e49-5f90-b80a-1aa86dfd33c6
-- title:
--   Lev Mem: moves iff
-- statement:
--   The Lev Mem construction uses the moves iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemColGroupIff.lean#L103-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemColGroupIff.lean#L103-L131

import Mathlib
import Definitions.hex_4e.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsComOfOf
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValConjSubLt
import Definitions.hex_85.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasResOfValSubLt
import Definitions.hex_a8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactOpenLatticeStabilizerAtPlaces
import Definitions.hex_1c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemColGroupIff
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.LevMem
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms
open NumberField IsDedekindDomain Matrix MeasureTheory ValuativeRel GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.AdForm GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LatPair
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (colGroup colPos)
open GlobalTheory.SymBridge
variable {D : D7}
set_option maxHeartbeats 1000000

theorem GlobalTheory.SeeSaw.LevMem.moves_iff {V : HSp D} {L : GlobalTheory.FinPl.Lat V} (hL : ∀ z, z ∈ L ↔ z ∈ intVec D V.rank) {κ : GA D V} {n : ℕ} (hn : V.rank = n)
    {y : GL (Fin n) (EF D)} (hy : finM V hn κ = y.1) :
    GlobalTheory.FinPl.Moves V κ L L (fun _ => True) ↔ IsInt (F := D.host.F) (E := D.host.E) y := by sorry
