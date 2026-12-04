-- Prove2me | Theorems.hex_4a.hex_e3.Thm_GlobalTheory_LeviShift_detMat_stdVec_apply
-- name    : GlobalTheory.LeviShift.detMat_stdVec_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:36:18.083316+00:00
-- url     : https://prove2.me/theorems/4ae35c59-4ae4-5c71-8068-5878544418fa
-- title:
--   Levi Shift: det Mat std Vec apply
-- statement:
--   The Levi Shift construction uses the det Mat std Vec apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ModulusCharacterProductEqAbsDet.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ModulusCharacterProductEqAbsDet.lean#L34-L38

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_d6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsAUnit
import Definitions.hex_82.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModulusCharacterProductEqAbsDet
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory.LeviShift
noncomputable section
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.LeviShift
variable {D : D7} {V : HSp D} (Φ : WittFrame V)

theorem GlobalTheory.LeviShift.detMat_stdVec_apply (j : Fin (wittIndex V)) (p : PA Φ.flag0) (a b : Supp (stdVec j)) :
    detMat Φ D.sp.cm (AF D.host.F) (stdVec j) p a b =
      Φ.coef D.sp.cm (AF D.host.F) a.1
        (GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.act D.sp.cm V (p : GA D V) (GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.coordR V (AF D.host.F) (Φ.e b.1))) := by sorry
