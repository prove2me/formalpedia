-- Prove2me | Theorems.hex_6e.hex_ea.Thm_GlobalTheory_LocGL_ProjLine_nonempty_equiv_parInd
-- name    : GlobalTheory.LocGL.ProjLine.nonempty_equiv_parInd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:52:50.701126+00:00
-- url     : https://prove2.me/theorems/6eeabd23-0927-51de-a7ce-d0c197f7706a
-- title:
--   Proj Line: nonempty equiv par Ind
-- statement:
--   The Proj Line construction uses the nonempty equiv par Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyEquivContraOfChar.lean#L297-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyEquivContraOfChar.lean#L297-L336

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
import Definitions.hex_83.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnSubMemOfRadial
import Definitions.hex_ca.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnMemAndOneMemOfSubMem
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix Topology
open scoped OnePoint
open GlobalTheory GlobalTheory.LocGL
open GlobalTheory.LocGL.ProjLine
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [DecidableEq k]

theorem GlobalTheory.LocGL.ProjLine.nonempty_equiv_parInd {η : kˣ →* ℂˣ} (hη : IsSmoothChar η) :
    Nonempty ((twist (smoothRep (funRep k)) (detChar _ η)).Equiv (parInd pts (ofChar (detLevi pts η)))) := by sorry
