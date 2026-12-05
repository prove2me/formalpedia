-- Prove2me | Theorems.hex_d8.hex_62.Thm_P2M_GlobalTheory_CompanionTheory_EpsteinMain_Hd_continuous_pairAt_g__96af27136220
-- name    : P2M_GlobalTheory_CompanionTheory_EpsteinMain_Hd_continuous_pairAt_g__96af27136220
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:14:15.19724+00:00
-- url     : https://prove2.me/theorems/d86211b1-c126-51e1-bb8a-5fba3c57c20a
-- title:
--   P2 M Global Theory Companion Theory Epstein Main Hd continuous pair At g  96af27136220: P2 M Global Theory Companion Theory Epstein Main Hd continuous pair At g  96af27136220
-- statement:
--   The P2 M Global Theory Companion Theory Epstein Main Hd continuous pair At g  96af27136220 construction uses the P2 M Global Theory Companion Theory Epstein Main Hd continuous pair At g  96af27136220 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SchwartzBruhatMajorants/ContinuousOnThetaCFunLtr.lean#L271-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SchwartzBruhatMajorants/ContinuousOnThetaCFunLtr.lean#L271-L277

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_7c.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchExponentEqZeroOfMulSelf
import Definitions.hex_2c.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalEquationPairEntirePartBound
import Definitions.hex_c7.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSetIntegralIoiOne
import Definitions.hex_23.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsSide
import Definitions.hex_1a.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCIntNeg
import Definitions.hex_8d.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCIntSmul
import Definitions.hex_9d.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearChangeMemSchwartzBruhatPi
import Definitions.hex_b4.hex_e5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_MeasurePreservingCompEquiv
import Definitions.hex_40.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCIntegrandMulDiagonalToNormOne
import Definitions.hex_48.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousTranslatedIntegrand
import Definitions.hex_78.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCIntLtrSubThetaCConst
import Definitions.hex_c1.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ExistsSchwartzBruhatPiMajorant
import Definitions.hex_c3.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolCharOneEq
import Definitions.hex_83.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ContinuousOnThetaCFunLtr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinMain GlobalTheory.CompanionTheory.EpsteinMain.Hd
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
  GroundTheory.Automorphic.GodementSection IdeleGroup PositivityTheory.RgEis Set Asymptotics
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
variable [Nonempty ι] (w : InfinitePlace k) {Ψ : (ι → 𝔸[k]) → ℂ}
  (hΨ : Ψ ∈ schwartzBruhatPi k ι) {ω : HeckeCharacter k} (hω : ω * ω = 1)

theorem P2M_GlobalTheory_CompanionTheory_EpsteinMain_Hd_continuous_pairAt_g__96af27136220 : Continuous fun A : GL ι 𝔸[k] ↦ (pairAt w hΨ hω A).g₀ := by sorry

alias «GlobalTheory».«CompanionTheory».«EpsteinMain».«Hd».«continuous_pairAt_g₀» := P2M_GlobalTheory_CompanionTheory_EpsteinMain_Hd_continuous_pairAt_g__96af27136220
