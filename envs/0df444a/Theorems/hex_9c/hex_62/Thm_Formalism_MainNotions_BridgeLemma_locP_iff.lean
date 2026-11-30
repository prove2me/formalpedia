-- Prove2me | Theorems.hex_9c.hex_62.Thm_Formalism_MainNotions_BridgeLemma_locP_iff
-- name    : Formalism.MainNotions.BridgeLemma.locP_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:57:20.694599+00:00
-- url     : https://prove2.me/theorems/9c62c077-adc1-5b57-81b8-6dbbde6f9bbf
-- title:
--   Bridge Lemma: loc P iff
-- statement:
--   The Bridge Lemma construction uses the loc P iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L642-L666
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L642-L666

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.MainNotions.BridgeLemma.locP_iff (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (p : PlF D)
    (hA : Agree δ M p) (c : D.host.F) (hc : c ≠ 0)
    (hv : valuation (D.s.atP p).Fp ((D.s.atP p).ιF c) = valuation (D.s.atP p).Fp (δ p)) (ν s : ℕ) (x : D.host.E) :
    tModInv δ p ν s x ∈ (M p).R ↔
      (D.s.atP p).ιE (x * algebraMap D.host.F D.host.E (((Lat.gS D : ℕ) : D.host.F) ^ 1 * c ^ ν)) ∈ (D.s.atP p).O ∧
      (D.s.atP p).ιE ((x - (-1) ^ s * D.conjF x) *
        algebraMap D.host.F D.host.E (((Lat.gS D : ℕ) : D.host.F) ^ 0 * c ^ ν)) ∈ (D.s.atP p).O := by sorry
