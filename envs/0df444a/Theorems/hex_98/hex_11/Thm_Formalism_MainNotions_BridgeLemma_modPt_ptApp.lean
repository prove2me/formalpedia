-- Prove2me | Theorems.hex_98.hex_11.Thm_Formalism_MainNotions_BridgeLemma_modPt_ptApp
-- name    : Formalism.MainNotions.BridgeLemma.modPt_ptApp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:03:54.921556+00:00
-- url     : https://prove2.me/theorems/9811a589-233f-4287-bb8e-06a6881fa1c9
-- title:
--   Bridge Lemma: mod Pt pt App
-- statement:
--   The Bridge Lemma construction uses the mod Pt pt App property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyPacketOfLocalModelsApprox.lean#L39-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyPacketOfLocalModelsApprox.lean#L39-L63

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

theorem Formalism.MainNotions.BridgeLemma.modPt_ptApp (δ : ∀ p, (D.s.atP p).Fp) (T T' : ℕ) (p : PlF D) {m : ℕ} (h : Point D.host.E m) (t : D.host.E)
    (ht : t ≠ 0) (s : ℕ) (hs : 1 ≤ s) (a : Loc.Pt (D.s.atP p).Ep (m + s))
    (ha : modPt δ T T' p (ptApp h t ht s hs) = some a) :
    ∃ (a0 : Loc.Pt (D.s.atP p).Ep m) (τ : ((D.s.atP p).Ep)ˣ), (τ : (D.s.atP p).Ep) = blkTop δ T T' p (m + 1) s t ∧
      a = a0.snoc τ ⟨s, hs⟩ := by sorry
