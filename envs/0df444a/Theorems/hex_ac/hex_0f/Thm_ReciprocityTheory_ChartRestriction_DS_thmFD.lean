-- Prove2me | Theorems.hex_ac.hex_0f.Thm_ReciprocityTheory_ChartRestriction_DS_thmFD
-- name    : ReciprocityTheory.ChartRestriction.DS.thmFD
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T17:09:54.148123+00:00
-- url     : https://prove2.me/theorems/ac0ff302-148e-5046-b4bd-1b9a69b18324
-- title:
--   DS: thm FD
-- statement:
--   The DS construction uses the thm FD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/ThmFD.lean#L21-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/ThmFD.lean#L21-L103

import Definitions.hex_a1.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdStep
import Definitions.hex_71.hex_8f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdUpper
import Definitions.hex_8b.hex_f6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SumNormAdjointSqEqHsOp
import Definitions.hex_fe.hex_01.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdLower
import Definitions.hex_0b.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdPointwise
import Definitions.hex_cd.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdConst
import Definitions.hex_0f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntegrableOfContinuousCompact
import Definitions.hex_3b.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Sandwich
import Definitions.hex_45.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ThmFD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.thmFD (hB3 : Lap.Base.TangentPairingStatement) {ε : Fin n → Bool} {lam : Fin n → ℝ} {h : ℝ} (hp : 1 ≤ pOf ε)
    (hq : 1 ≤ qOf ε) (hlam : IsHCParam lam) (hgap : GapAtLeast ε lam h) (hh : thrStar ε + 1 < h)
    (dfun : (Fin n → ℝ) → ℝ)
    (hstep : ∀ (μ : Fin n → ℝ) (s : Fin n), IsHCParam μ → GapAtLeast ε μ h →
      GapAtLeast ε (μ + Pi.single s 1) h → StrictAnti (μ + Pi.single s 1) → dfun (μ + Pi.single s 1) = dfun μ * ratioV μ s)
    (H : ℕ → Type) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℂ (H t)] [∀ t, CompleteSpace (H t)]
    (σ : ∀ t : ℕ, Matrix (Fin n) (Fin n) ℂ → (H t →L[ℂ] H t)) (T : ∀ t : ℕ, KType ε (lowK ε (lamT lam t)))
    (j : ∀ t : ℕ, (T t).V →L[ℂ] H t)
    (hF : ∀ᶠ t in Filter.atTop, FData ε (lamT lam t) (σ t) (T t) (j t))
    (hsm : ∀ᶠ t in Filter.atTop, ∃ (H' : Type) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H')
      (σ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')) (w' : H'), Lap.Base.IsHWSmooth ε σ' (lamT lam t) w' ∧
        ∀ z : PCoord ε → ℂ, ⟪w', σ' (NormedSpace.exp (pmat z)) w'⟫_ℂ =
          ⟪(T t).w, fF ε (lamT lam t) (T t) (pmat z) (T t).w⟫_ℂ)
    (hd : ∀ᶠ t in Filter.atTop, Formalism.MainNotions.S.IsFdeg (muCD ε) (σ t) (dfun (lamT lam t))) :
    dfun lam = dimVlam lam := by sorry
