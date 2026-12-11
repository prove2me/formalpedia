-- Prove2me | Theorems.hex_c2.hex_44.Thm_GlobalTheory_AdForm_MovesOne_moves_one
-- name    : GlobalTheory.AdForm.MovesOne.moves_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T15:09:59.19003+00:00
-- url     : https://prove2.me/theorems/c2449220-f203-5343-92d7-5a5dfa5a1336
-- title:
--   Moves One: moves one
-- statement:
--   The Moves One construction uses the moves one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicTranslateOneEqStandardLattice.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicTranslateOneEqStandardLattice.lean#L19-L25

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_c9.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StrongApproximationDecomposition
import Definitions.hex_97.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicTranslateOneEqStandardLattice
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f9.hex_20.Thm_GlobalTheory_SW_Base_moves_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.MovesOne

theorem GlobalTheory.AdForm.MovesOne.moves_one : ∀ (D : D7) (V : HSp D) (n : ℕ) (hn : V.rank = n) (N : Submodule (𝓞 D.host.E) (Fin n → D.host.E)),
    Moves V hn 1 N → N = Formalism.L2.Col.stdLat D.host.E n := by sorry
