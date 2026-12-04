-- Prove2me | Theorems.hex_78.hex_48.Thm_GlobalTheory_KerJ_FiCore_lawAt_sum
-- name    : GlobalTheory.KerJ.FiCore.lawAt_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:26:51.144882+00:00
-- url     : https://prove2.me/theorems/7848dcac-5a22-53ea-b65f-24709bc02f99
-- title:
--   Fi Core: law At sum
-- statement:
--   The Fi Core construction uses the law At sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelOperatorMapsStabiliserEquivariantForms.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelOperatorMapsStabiliserEquivariantForms.lean#L21-L27

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_05.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FormsAre
import Definitions.hex_1b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairKernelMapsStepWeightValuesStatement
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairKernelTermTargetStabiliserLawStatement
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelOperatorMapsStabiliserEquivariantForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms Formalism.L2.Col Formalism.L2.DIV Formalism.HermitianLatticesTheory GlobalTheory.KerJ NumberField IsDedekindDomain Classical
open GlobalTheory GlobalTheory.KerJ GlobalTheory.KerJ.FiCore

theorem GlobalTheory.KerJ.FiCore.lawAt_sum {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} (O : GL3Theta.LiftObj D C) (i : ℕ)
    (g : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E × ℂ)
    {κ : Type} (s : Finset κ) (w : κ → ℂ) (f : κ → C.Y i → ℂ) (h : ∀ c, LawAt O i g (f c)) :
    LawAt O i g (∑ c ∈ s, w c • f c) := by sorry
