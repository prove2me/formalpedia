-- Prove2me | Theorems.hex_95.hex_c9.Thm_GlobalTheory_LevTransl_datum_sum
-- name    : GlobalTheory.LevTransl.datum_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:38:30.651071+00:00
-- url     : https://prove2.me/theorems/95c9223f-1b23-5616-a09b-eaba73a9b7eb
-- title:
--   Lev Transl: datum sum
-- statement:
--   The Lev Transl construction uses the datum sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsConstTwistedSumFockVectorsPrincipalDatum.lean#L199-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsConstTwistedSumFockVectorsPrincipalDatum.lean#L199-L253

import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Definitions.hex_10.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesTypeUnderSupportedLifts
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialisedUniversalSeriesEqTwistedThetaSeries
import Definitions.hex_b9.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConstTwistedSumFockVectorsPrincipalDatum
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_6c.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitPlaceUnitaryEvaluation_SplitRepresentatives_cm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField GlobalTheory.ExportSeries
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.LevTransl
variable {D : D7} {S T : HSp D}
open GlobalTheory.ExportSeries.DualType Matrix
open Classical

theorem GlobalTheory.LevTransl.datum_sum (B : Base S T) {ψ : Twist D Circle} (hQ : B.admitted ψ.Q) {ι : Type} [Fintype ι] (g : ι → GA D S)
    (hk : ∀ i, Lev.finE S (g i) ∈ lev D.sp.cm S.gram B.F.βS (B.levS ψ))
    (inj : ∀ i j, rTup B.F.βS (B.levS ψ) (Lev.finE S (g i)) = rTup B.F.βS (B.levS ψ) (Lev.finE S (g j)) → i = j)
    (surj : ∀ p ∈ B.G.P.H, ∃ i, rTup B.F.βS (B.levS ψ) (Lev.finE S (g i)) = p) (x : WO S T) :
    B.F.datumFn B.G (B.de.Q ∪ ψ.Q) (B.locFn ψ.Q fun PP => flat (ψ.resC PP.1)) x =
      ∑ i, ((levFn B.F.βS (B.levS ψ) (Lev.finE S (g i)) * vacC B ψ (g i) 1 : ℂˣ) : ℂ) *
        B.F.datumFn (GlobalTheory.FlatVecSum.princG B.G) (B.de.Q ∪ ψ.Q) (B.locFn ψ.Q fun PP => flat (ψ.resC PP.1))
          (actO S T (g i)⁻¹ 1 x) := by sorry
