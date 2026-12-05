-- Prove2me | Theorems.hex_8f.hex_dc.Thm_GlobalTheory_SphPar_exists_prime_notMem
-- name    : GlobalTheory.SphPar.exists_prime_notMem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:02:49.664777+00:00
-- url     : https://prove2.me/theorems/8fdc41cf-a46f-5a59-9f20-4947812188bd
-- title:
--   Sph Par: exists prime not Mem
-- statement:
--   The Sph Par construction uses the exists prime not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitDetRowOfGaloisRow.lean#L185-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitDetRowOfGaloisRow.lean#L185-L190

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_1b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlaces
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LinearCoefficientData
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_83.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceOffLevelSetProperties
import Definitions.hex_95.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRepresentativesOfSupportStatement
import Definitions.hex_9f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorSupportTransferRankStatement
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalCoefficientElementarySymmStatement
import Definitions.hex_99.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionDualLabelStatement
import Definitions.hex_33.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabelStatement
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyScaledInverse
import Definitions.hex_8c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedConjugatePlaceUniformiserStatement
import Definitions.hex_ce.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularWeightsOfGapTwo
import Definitions.hex_55.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitDetRowOfGaloisRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta
open Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.DIV Polynomial GlobalTheory.IndefiniteRowSideFullHecke.PolarisedDualSystem GlobalTheory.HeckeParts
open Formalism.IndefR.Bridge (SplitOff)
open scoped TensorProduct
open GlobalTheory GlobalTheory.SphPar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.ConjugateSelfDual
variable {D : D7}
variable {V : HSp D} {J : Set (GA D V)} {χ : GA D V → ℂ} {S : Finset (HeightOneSpectrum (𝓞 D.host.F))}
  {lab : HeightOneSpectrum (𝓞 D.host.E) → List ℤ → Prop} {c c' : Sys D}

theorem GlobalTheory.SphPar.exists_prime_notMem (P : HeightOneSpectrum (𝓞 D.host.E)) : ∃ l : ℕ, l.Prime ∧ ((l : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal := by sorry
