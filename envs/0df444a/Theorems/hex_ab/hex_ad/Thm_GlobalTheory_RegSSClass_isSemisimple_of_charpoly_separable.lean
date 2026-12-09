-- Prove2me | Theorems.hex_ab.hex_ad.Thm_GlobalTheory_RegSSClass_isSemisimple_of_charpoly_separable
-- name    : GlobalTheory.RegSSClass.isSemisimple_of_charpoly_separable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T21:13:50.441795+00:00
-- url     : https://prove2.me/theorems/abad7236-2177-5834-b9a9-0891dfb3e323
-- title:
--   Reg SSClass: is Semisimple of charpoly separable
-- statement:
--   The Reg SSClass construction uses the is Semisimple of charpoly separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilpotentEqZeroOfCommuteSepAlg.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilpotentEqZeroOfCommuteSepAlg.lean#L63-L67

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticTraceFromModelStatement
import Definitions.hex_da.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentEqZeroOfCommuteSepAlg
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
open GlobalTheory.TruncKer GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt GlobalTheory.Chamber GlobalTheory.Cusp
open GlobalTheory GlobalTheory.RegSSClass

theorem GlobalTheory.RegSSClass.isSemisimple_of_charpoly_separable {K : Type} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (h : A.charpoly.Separable) : Module.End.IsSemisimple (Matrix.toLin' A) := by sorry
