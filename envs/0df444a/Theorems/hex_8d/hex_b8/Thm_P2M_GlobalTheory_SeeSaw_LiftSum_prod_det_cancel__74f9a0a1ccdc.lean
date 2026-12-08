-- Prove2me | Theorems.hex_8d.hex_b8.Thm_P2M_GlobalTheory_SeeSaw_LiftSum_prod_det_cancel__74f9a0a1ccdc
-- name    : P2M_GlobalTheory_SeeSaw_LiftSum_prod_det_cancel__74f9a0a1ccdc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:07:40.551893+00:00
-- url     : https://prove2.me/theorems/8db85c77-e08c-57fb-8f75-9c2a932e50fe
-- title:
--   P2 M Global Theory See Saw Lift Sum prod det cancel  74f9a0a1ccdc: P2 M Global Theory See Saw Lift Sum prod det cancel  74f9a0a1ccdc
-- statement:
--   The P2 M Global Theory See Saw Lift Sum prod det cancel  74f9a0a1ccdc construction uses the P2 M Global Theory See Saw Lift Sum prod det cancel  74f9a0a1ccdc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLiftsAllChartsEqClassSum.lean#L102-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLiftsAllChartsEqClassSum.lean#L102-L108

import Mathlib
import Definitions.hex_6c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnFramesRdApply
import Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
import Definitions.hex_00.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSubstitutionIdentities
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCompactGinfCOfOntoUni
import Definitions.hex_e5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameValuesPolynomialDetStableHomogeneous
import Definitions.hex_f4.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawScalarFormsLawsOnClassDataStatement
import Definitions.hex_f6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteElementsActFockVectorsThroughDatumStatement
import Definitions.hex_58.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftsAllChartsEqClassSum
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.LiftSum
variable {D : D7}

theorem P2M_GlobalTheory_SeeSaw_LiftSum_prod_det_cancel__74f9a0a1ccdc {ι : Type} [Fintype ι] {a : ℕ} (u y : ι → Matrix (Fin a) (Fin a) ℂ) (hy : ∀ τ, (y τ).det ≠ 0) (s : ι → ℤ) :
    (∏ τ, (y τ).det ^ s τ) * ∏ τ, (u τ * y τ).det ^ (-s τ) = ∏ τ, (u τ).det ^ (-s τ) := by sorry

alias «GlobalTheory».«SeeSaw».«LiftSum».«prod_det_cancel'» := P2M_GlobalTheory_SeeSaw_LiftSum_prod_det_cancel__74f9a0a1ccdc
