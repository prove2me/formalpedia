-- Prove2me | Theorems.hex_90.hex_d7.Thm_GlobalTheory_ConjLine_isThetaFunO_tr
-- name    : GlobalTheory.ConjLine.isThetaFunO_tr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:05:34.741938+00:00
-- url     : https://prove2.me/theorems/90d7cc22-e0c1-5450-b8b1-71d4beeeeecd
-- title:
--   Conj Line: is Theta Fun O tr
-- statement:
--   The Conj Line construction uses the is Theta Fun O tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilRepConjSourceLineEqTargetLine.lean#L49-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilRepConjSourceLineEqTargetLine.lean#L49-L84

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_28.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilConjugationAdjointRuleStandardCharStatement
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_12.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHaarFundamentalDomainIsometryTransportStatement
import Definitions.hex_80.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNeZeroAtZero
import Definitions.hex_f2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepConjSourceLineEqTargetLine
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.ConjLine
open GlobalTheory.Mem.Isom
variable {D : D7}
variable {V V' : HSp D} (I : IsoMat V V')

theorem GlobalTheory.ConjLine.isThetaFunO_tr (S : HSp D) {ψ : AddChar (AF D.host.F) ℂ} {f : WO S V → ℂ} (hf : IsThetaFunO ψ S V f) :
    IsThetaFunO ψ S V' (I.trW S f) := by sorry
