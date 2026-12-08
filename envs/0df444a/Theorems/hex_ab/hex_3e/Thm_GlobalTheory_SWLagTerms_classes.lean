-- Prove2me | Theorems.hex_ab.hex_3e.Thm_GlobalTheory_SWLagTerms_classes
-- name    : GlobalTheory.SWLagTerms.classes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:47:31.236519+00:00
-- url     : https://prove2.me/theorems/ab3e30be-34c3-51b5-bee8-4accb54c4f68
-- title:
--   SWLag Terms: classes
-- statement:
--   The SWLag Terms construction uses the classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SiegelEisensteinDoubledThetaTermsEqLagrangianInt.lean#L48-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SiegelEisensteinDoubledThetaTermsEqLagrangianInt.lean#L48-L90

import Mathlib
import Definitions.hex_4f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DblApply
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_dc.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntegrandPeriodic
import Definitions.hex_b3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameOfFst
import Definitions.hex_04.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelWeilDoublingProductRationalTranslateEqFramStatement
import Definitions.hex_48.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralHermitianAdjointCovolOnePeriodicEqStatement
import Definitions.hex_99.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDoubledLagrangianOfRationalUnitaryFrameStatement
import Definitions.hex_d0.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubledLagrangianEqIffSiegelParabolicCosetStatement
import Definitions.hex_4a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalUnitaryDoubledLagrangianFrameWittStatement
import Definitions.hex_3e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelEisensteinDoubledThetaTermsEqLagrangianInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory.RawLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SWLagTerms
variable {D : D7}

theorem GlobalTheory.SWLagTerms.classes (W : HSp D) :
    ∃ e : GlobalTheory.Eis.Cosets (GlobalTheory.Doubling.siegel W) (GQ (GlobalTheory.Doubling.dblSp W)) ≃ Lag W, ∀ q,
      ∃ g₀ : Matrix (Fin (W.rank + W.rank)) (Fin (W.rank + W.rank)) D.host.E,
        Formalism.L2.Theta.mt (GlobalTheory.Doubling.dblSp W) ((q.out : GQ (GlobalTheory.Doubling.dblSp W)) : GA D (GlobalTheory.Doubling.dblSp W)) =
          g₀.map (incA D) ∧ IsLagFrame W (e q) (frameOf W g₀) := by sorry
