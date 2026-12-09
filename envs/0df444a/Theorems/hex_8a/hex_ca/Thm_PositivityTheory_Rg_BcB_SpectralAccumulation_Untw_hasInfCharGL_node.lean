-- Prove2me | Theorems.hex_8a.hex_ca.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Untw_hasInfCharGL_node
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Untw.hasInfCharGL_node
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T00:41:55.625189+00:00
-- url     : https://prove2.me/theorems/8acae93f-c040-5a68-b3d4-4a1de3f8748c
-- title:
--   Untw: has Inf Char GL node
-- statement:
--   The Untw construction uses the has Inf Char GL node property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/UntwistedCharacters/HasInfCharGLTopZero.lean#L37-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/UntwistedCharacters/HasInfCharGLTopZero.lean#L37-L50

import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_76.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_InfInd2Holds
import Definitions.hex_dd.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceOperatorEigenvalueSum
import Definitions.hex_ef.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieCentralElementTrace
import Definitions.hex_b1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivSplitCentre
import Definitions.hex_8b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasInfCharGL
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeSpehOfDiscreteSeries
import Definitions.hex_b2.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_UntwistedCharacters_HasInfCharGLTopZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Untw
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Untw.hasInfCharGL_node {r s : ℕ} {U₁ : Submodule ℂ (Sm E r)} {U₂ : Submodule ℂ (Sm E s)} {τ : E →+* ℂ}
    {m₁ m₂ : Multiset ℂ} (h₁ : HasInfCharGL U₁ τ m₁) (h₂ : HasInfCharGL U₂ τ m₂) :
    HasInfCharGL (Submodule.span ℂ {φ | MemInd2 (tw U₁ ((s : ℂ) / 2)) (tw U₂ (-(r : ℂ) / 2)) φ}) τ (m₁ + m₂) := by sorry
