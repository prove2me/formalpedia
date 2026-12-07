-- Prove2me | Theorems.hex_b0.hex_ed.Thm_PositivityTheory_RgBcC_Bridge_gelfToCap
-- name    : PositivityTheory.RgBcC.Bridge.gelfToCap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:40:00.109478+00:00
-- url     : https://prove2.me/theorems/b0edd646-cf79-500e-b3e9-1ea72e105031
-- title:
--   Bridge: gelf To Cap
-- statement:
--   The Bridge construction uses the gelf To Cap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/InfinitesimalCharacterGL/NatDegreeDefectGelf.lean#L231-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/InfinitesimalCharacterGL/NatDegreeDefectGelf.lean#L231-L264

import Definitions.hex_28.hex_c9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_EopW
import Definitions.hex_9f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CapelliOfGelfand
import Definitions.hex_40.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QminorPolyMap
import Definitions.hex_70.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetAddOneSubEqSumQminorStatement
import Definitions.hex_9d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TracedQminorComatrixTruncatedInverseStatement
import Definitions.hex_f1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetPolyMapMonicStatement
import Definitions.hex_ea.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceElementGelfandPolynomialFormula
import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Polynomial Finset Formalism.REAL
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Bridge

theorem PositivityTheory.RgBcC.Bridge.gelfToCap (V : Type) [AddCommGroup V] [Module ℂ V] (m : ℕ)
    (M : Fin (m + 1) → Fin (m + 1) → Module.End ℂ V) (χ : Fin (m + 1) → ℂ) (v : V) (hM : GlRel M)
    (hv : ∀ k, etr M k v = GlobalTheory.Dec.gelfVal χ k • v) (Y : ℂ) :
    qdet M (Y + (((m + 1 : ℕ) : ℂ) - 1) / 2) v = Formalism.QuantumDeterminants.capP χ Y • v := by sorry
