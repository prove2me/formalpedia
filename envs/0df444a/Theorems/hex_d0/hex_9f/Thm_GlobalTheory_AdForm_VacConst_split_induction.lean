-- Prove2me | Theorems.hex_d0.hex_9f.Thm_GlobalTheory_AdForm_VacConst_split_induction
-- name    : GlobalTheory.AdForm.VacConst.split_induction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:25:24.351939+00:00
-- url     : https://prove2.me/theorems/d09ff3d3-6b96-514d-bf5d-e0a649942e23
-- title:
--   Vac Const: split induction
-- statement:
--   The Vac Const construction uses the split induction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitInduction.lean#L24-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitInduction.lean#L24-L39

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_7a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardPairAlongChainStatement
import Definitions.hex_86.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNonzeroMoveConstantStatement
import Definitions.hex_fe.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveSplitSupportInvariantStatement
import Definitions.hex_38.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveCompactLevelInvariantStatement
import Definitions.hex_2a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveRationalInvariantStatement
import Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StrongApproximationDecompositionStatement
import Definitions.hex_35.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitInduction
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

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
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.VacConst

theorem GlobalTheory.AdForm.VacConst.split_induction {D : D7} (V : HSp D) (P : GA D V → Prop)
    (hP : ∀ g ∈ GfC V, P g → ∀ e, IsSplitIdem D e → ∀ s, Formalism.L2.Theta.SuppAt e V s → P (s * g))
    {s : GA D V} (hs : s ∈ splitPart V) : s ∈ GfC V ∧ ∀ g ∈ GfC V, P g → P (s * g) := by sorry
