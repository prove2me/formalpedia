-- Prove2me | Theorems.hex_b6.hex_ca.Thm_Formalism_L2_SG_KappaOffDiagonal_eqvGen_eq_of
-- name    : Formalism.L2.SG.KappaOffDiagonal.eqvGen_eq_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T14:06:59.561064+00:00
-- url     : https://prove2.me/theorems/b6ca3b18-9890-5107-b909-4fa4832328ef
-- title:
--   Kappa Off Diagonal: eqv Gen eq of
-- statement:
--   The Kappa Off Diagonal construction uses the eqv Gen eq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/KppOffCOfSteps.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/KppOffCOfSteps.lean#L26-L32

import Mathlib
import Definitions.hex_ea.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KappaOffDiagonal
import Definitions.hex_9a.hex_a9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TermAttrConst
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {α : Type*} {r : α → α → Prop}

theorem Formalism.L2.SG.KappaOffDiagonal.eqvGen_eq_of {β : Type*} (f : α → β) (hf : ∀ a b, r a b → f a = f b) {a b : α} (h : Relation.EqvGen r a b) :
    f a = f b := by sorry
