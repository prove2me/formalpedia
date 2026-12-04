-- Prove2me | Theorems.hex_9a.hex_d2.Thm_GlobalTheory_KerTrans_toPair_fin
-- name    : GlobalTheory.KerTrans.toPair_fin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:11:03.410184+00:00
-- url     : https://prove2.me/theorems/9ad2bc85-cede-584e-b84b-e1b87becaaee
-- title:
--   Ker Trans: to Pair fin
-- statement:
--   The Ker Trans construction uses the to Pair fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockCompMulFin.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockCompMulFin.lean#L15-L17

import Mathlib
import Definitions.hex_a1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEq
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_16.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KerMovedVec
import Definitions.hex_54.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCompMulFin
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.TopZeroInv
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.KerTrans
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}

theorem GlobalTheory.KerTrans.toPair_fin (p : Pair T) (k : FinPt G p.small) :
    (G.toPair p k.1 1).1 ∈ GfC (G.pS p) ∧ (G.toPair p k.1 1).2 ∈ GfC (G.pT p) := by sorry
