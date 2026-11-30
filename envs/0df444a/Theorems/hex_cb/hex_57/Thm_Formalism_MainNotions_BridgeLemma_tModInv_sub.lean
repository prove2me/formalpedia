-- Prove2me | Theorems.hex_cb.hex_57.Thm_Formalism_MainNotions_BridgeLemma_tModInv_sub
-- name    : Formalism.MainNotions.BridgeLemma.tModInv_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:01:53.062628+00:00
-- url     : https://prove2.me/theorems/cb57fcb4-2d41-599e-a5ee-7c8ca4a5b63d
-- title:
--   Bridge Lemma: t Mod Inv sub
-- statement:
--   The Bridge Lemma construction uses the t Mod Inv sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyPacketOfLocalModelsApprox.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyPacketOfLocalModelsApprox.lean#L73-L77

import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_f9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellSchur
import Definitions.hex_40.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfLocalModelsApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
open scoped nonZeroDivisors
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.MainNotions.BridgeLemma.tModInv_sub (δ : ∀ p, (D.s.atP p).Fp) (p : PlF D) (ν s : ℕ) (x y : D.host.E) :
    tModInv δ p ν s (x - y) = tModInv δ p ν s x - tModInv δ p ν s y := by sorry
