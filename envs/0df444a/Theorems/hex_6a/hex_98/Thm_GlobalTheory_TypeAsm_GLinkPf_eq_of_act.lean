-- Prove2me | Theorems.hex_6a.hex_98.Thm_GlobalTheory_TypeAsm_GLinkPf_eq_of_act
-- name    : GlobalTheory.TypeAsm.GLinkPf.eq_of_act
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:18:08.090364+00:00
-- url     : https://prove2.me/theorems/6a98c92f-68a6-5817-bf62-2ab66b0a5910
-- title:
--   GLink Pf: eq of act
-- statement:
--   The GLink Pf construction uses the eq of act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPointsBaseLatticeStabilizerFixedFrameUnipote.lean#L95-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPointsBaseLatticeStabilizerFixedFrameUnipote.lean#L95-L106

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_fb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProof
import Definitions.hex_1e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivFramesSameSecondLatticeFiberProof
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_7c.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibRat
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_ca.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointsBaseLatticeStabilizerFixedFrameUnipote
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.GLinkPf
variable {D : D7} {X : HidaSetting D}

theorem GlobalTheory.TypeAsm.GLinkPf.eq_of_act (C : Choice X 1) {m m' : D.what₂.Tau → Formalism.QuantumDeterminants.Mt D.R.k D.R.rS}
    {n : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (h : ∀ τ y, Matrix.of (m τ) *ᵥ phiV C τ y = phiV C τ (n y))
    (h' : ∀ τ y, Matrix.of (m' τ) *ᵥ phiV C τ y = phiV C τ (n y)) : m = m' := by sorry
