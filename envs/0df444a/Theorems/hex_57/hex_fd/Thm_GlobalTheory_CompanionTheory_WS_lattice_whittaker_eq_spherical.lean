-- Prove2me | Theorems.hex_57.hex_fd.Thm_GlobalTheory_CompanionTheory_WS_lattice_whittaker_eq_spherical
-- name    : GlobalTheory.CompanionTheory.WS.lattice_whittaker_eq_spherical
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:55:47.894418+00:00
-- url     : https://prove2.me/theorems/57fd46ab-fa1b-526f-99e5-5dcb0c3bacd8
-- title:
--   WS: lattice whittaker eq spherical
-- statement:
--   The WS construction uses the lattice whittaker eq spherical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactWhittakerMemSphericalSpan.lean#L310-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactWhittakerMemSphericalSpan.lean#L310-L324

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_91.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierSchwartzBruhatPlaneStatement
import Definitions.hex_9e.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerLowerLeftNonzeroStatement
import Definitions.hex_71.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerUpperTriangularCaseStatement
import Definitions.hex_02.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableTwistedSectionLineStatement
import Definitions.hex_14.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSplitWhittakerDensityStatement
import Definitions.hex_ef.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatPlaneRightTranslateStatement
import Definitions.hex_8f.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetIndicatorSchwartzBruhatStatement
import Definitions.hex_61.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatPlaneCosetSpanStatement
import Definitions.hex_85.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanSetEqLatticePreimageStatement
import Definitions.hex_f4.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeAnnulusCosetDecompositionStatement
import Definitions.hex_b0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetIndicatorUnitScalingStatement
import Definitions.hex_d3.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardLatticeIntegralGL2InvariantStatement
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWhittakerLeftUnipotentStatement
import Definitions.hex_5d.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralLatticeTorusFormulaStatement
import Definitions.hex_8a.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterAnnulusIntegralStatement
import Definitions.hex_59.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurPolynomialGL2SumStatement
import Definitions.hex_6b.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusHalfUniformizerPowerStatement
import Definitions.hex_fc.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerMemSphericalSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WS.lattice_whittaker_eq_spherical {χ : AddChar F Circle} (hχ : IsStd χ) {c₁ c₂ : Fˣ →* ℂˣ} (h₁ : IsUnit1 c₁) (h₂ : IsUnit1 c₂)
    (u₁ : IsUnramifiedChar c₁) (u₂ : IsUnramifiedChar c₂) (g : GL (Fin 2) F) :
    WL χ c₁ c₂ (lat0 F) g =
      Spherical.sphericalWhittaker (Circle.coeHom.compAddChar χ) ![c₁ (unifUnit F), c₂ (unifUnit F)] g := by sorry
