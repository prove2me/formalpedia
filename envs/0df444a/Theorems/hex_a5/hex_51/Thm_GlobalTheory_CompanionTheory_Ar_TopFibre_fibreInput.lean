-- Prove2me | Theorems.hex_a5.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_TopFibre_fibreInput
-- name    : GlobalTheory.CompanionTheory.Ar.TopFibre.fibreInput
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T06:07:30.476027+00:00
-- url     : https://prove2.me/theorems/a55129bb-d627-5abb-9693-700b1d075285
-- title:
--   Top Fibre: fibre Input
-- statement:
--   The Top Fibre construction uses the fibre Input property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootModelFlagHeight.lean#L78-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootModelFlagHeight.lean#L78-L110

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_6e.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricHermitianBundleStatement
import Definitions.hex_b5.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OrthogonalMetricFlagDegreeStatement
import Definitions.hex_01.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightInvariantScalingStatement
import Definitions.hex_7c.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsOrthogonalLieMetricStatement
import Definitions.hex_da.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NumberFieldPointIntegralModelStatement
import Definitions.hex_1f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLineDegreeFormulaStatement
import Definitions.hex_01.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptLieMetricBoundStatement
import Definitions.hex_97.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootModelFlagHeight
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TopFibre

theorem GlobalTheory.CompanionTheory.Ar.TopFibre.fibreInput : N1ab → PartI → Geo.ResK.ResKStatement → GlobalTheory.Published.SemiAbelianHomExtension → SlopeBoundSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) [Fintype (CMType H)] (R : Top.RootModel (CMType H) (D.p + D.q)) (𝔐 : HodgeCpt Y S R.y) (Fl : 𝔐.Flag) (e : CMType H × Fin (D.p + D.q) → R.Ω), 1 ≤ D.p + D.q → Fl.RootLines R.xdeg e → Ht.FibreInput R := by sorry
