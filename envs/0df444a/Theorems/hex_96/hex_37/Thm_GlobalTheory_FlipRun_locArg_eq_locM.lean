-- Prove2me | Theorems.hex_96.hex_37.Thm_GlobalTheory_FlipRun_locArg_eq_locM
-- name    : GlobalTheory.FlipRun.locArg_eq_locM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:08:13.396181+00:00
-- url     : https://prove2.me/theorems/963740a1-39e9-545e-98c3-c166ae90543c
-- title:
--   Flip Run: loc Arg eq loc M
-- statement:
--   The Flip Run construction uses the loc Arg eq loc M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsClassSumSchwartzProductsGridPath.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsClassSumSchwartzProductsGridPath.lean#L17-L35

import Mathlib
import Definitions.hex_c9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PathArgsOfNotMem
import Definitions.hex_6d.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsClassSumSchwartzProductsGridPath
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.FlipRun
open GlobalTheory.FunObj.LocTensor
open scoped ValuativeRel
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}

theorem GlobalTheory.FlipRun.locArg_eq_locM (B : Frames G) {t : T} {a : Arrow T} (ha : IsGridArrow D.R.m t a) :
    ∃ (β : GL (Fin (G.pT a.pair).rank) (Lev.EAf D)) (β' : GL (Fin (G.pS a.pair).rank) (Lev.EAf D)), ∀ w,
      ∃ (f : Fin ((locGrid G t w).rank (edgeOf a).tgt) → Fin (G.pS a.pair).rank)
        (g : Fin ((locGrid G t w).rank (edgeOf a).src) → Fin (G.pT a.pair).rank),
        f.Surjective ∧ g.Surjective ∧ ∀ x r c, locArg B t w a x r c = locM β β' w x (g c) (f r) := by sorry
