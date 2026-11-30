-- Prove2me | Theorems.hex_d4.hex_7d.Thm_Formalism_MainNotions_BridgeLemma_vanish_of
-- name    : Formalism.MainNotions.BridgeLemma.vanish_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:02:54.217792+00:00
-- url     : https://prove2.me/theorems/d47d241b-292e-5869-9a4d-4c4de77cdba6
-- title:
--   Bridge Lemma: vanish of
-- statement:
--   The Bridge Lemma construction uses the vanish of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyPacketOfLocalModelsApprox.lean#L122-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyPacketOfLocalModelsApprox.lean#L122-L144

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

theorem Formalism.MainNotions.BridgeLemma.vanish_of (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p) (hd : ∀ p, IsDiffGen δ p) (h1 : adm1 D) (m s : ℕ) (hs : 1 ≤ s)
    (hms : m + s ≤ D.R.rS + 1) (hne : ¬ (m + s = D.R.rS + 1 ∧ s = 1)) (T T' : ℕ) (hfin : Gfin δ M T T')
    (h h' : Point D.host.E m) (t t' : D.host.E) (ht : t ≠ 0) (ht' : t' ≠ 0)
    (hK : Kglob δ M T T' (m + s) (ptApp h t ht s hs) (ptApp h' t' ht' s hs) ≠ 0) :
    t⁻¹ - t'⁻¹ ∈ LaP (D := D) (nu D.R.rS (m + 1) (m + s)) s ∧ (m + s = D.R.rS + 1 → s = 1 → t = t') := by sorry
