-- Prove2me | Theorems.hex_85.hex_0c.Thm_GlobalTheory_LocalDensityCompare_lattice_compact_open
-- name    : GlobalTheory.LocalDensityCompare.lattice_compact_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:39:31.213461+00:00
-- url     : https://prove2.me/theorems/850cb443-05c6-4249-b004-88b62d7648f8
-- title:
--   Local Density Compare: lattice compact open
-- statement:
--   The Local Density Compare construction uses the lattice compact open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsSelfDualLatticeIff.lean#L77-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsSelfDualLatticeIff.lean#L77-L109

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FibOfZero
import Definitions.hex_a7.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualUnramifiedPlaces
import Definitions.hex_82.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_DualExponentDensity
import Definitions.hex_6e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplitStatement
import Definitions.hex_01.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInertStatement
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplitStatement
import Definitions.hex_ad.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExistsStatement
import Definitions.hex_a8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralClosureCompletedCMAlgebraCompactOpenStatement
import Definitions.hex_95.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExtStatement
import Definitions.hex_9e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCompactOpenUnitsSubgroupContinuousSqrtStatement
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddHaarMapSmulOfNormEqOneStatement
import Definitions.hex_70.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasureEqZeroOfFiniteInterLinesStatement
import Definitions.hex_74.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AveragedFibreMeasureComplFibreEqZeroStatement
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HaarDisintegrationAveragedFibreMeasuresStatement
import Definitions.hex_82.hex_10.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegrableContinuousOnAveragedFibreIntegralStatement
import Definitions.hex_f5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyUnivOfNullConeStatement
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContDensityOnEqFibreMassStatement
import Definitions.hex_3a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSelfDualLatticeIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open GlobalTheory GlobalTheory.LocalDensityCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)

theorem GlobalTheory.LocalDensityCompare.lattice_compact_open (hσ : IsCMExt F E σ)
    (L : Submodule (GlobalTheory.IndefiniteRowSideFullHecke.PlaceSplittingTypes.maxOrder F E v) (Fin M → Fv F v ⊗[F] E)) (hfg : L.FG)
    (hsp : Submodule.span (Fv F v ⊗[F] E) (L : Set (Fin M → Fv F v ⊗[F] E)) = ⊤) :
    IsCompact (GlobalTheory.IndefiniteRowSideFullHecke.PlaceSplittingTypes.latTup v L) ∧ IsOpen (GlobalTheory.IndefiniteRowSideFullHecke.PlaceSplittingTypes.latTup v L) := by sorry
