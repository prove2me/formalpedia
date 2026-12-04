-- Prove2me | Theorems.hex_6f.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DefiniteUnitaryAction_pairAt_smul_right
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction.pairAt_smul_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:16:34.991484+00:00
-- url     : https://prove2.me/theorems/6fb6a1d1-03dc-5538-bad2-9c74ca7fa945
-- title:
--   Definite Unitary Action: pair At smul right
-- statement:
--   The Definite Unitary Action construction uses the pair At smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/DefiniteUnitaryAction.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/DefiniteUnitaryAction.lean#L34-L37

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DefiniteUnitaryAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K) (σ : K →+* ℂ)

theorem GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction.pairAt_smul_right (a : K) (x y : S.V) : pairAt S σ x (a • y) = σ a * pairAt S σ x y := by sorry
