-- Prove2me | Theorems.hex_cc.hex_40.Thm_Formalism_L2_SG_Pf_sum_wt_mul_massS_le_inv_pow_mul_total_mass
-- name    : Formalism.L2.SG.Pf.sum_wt_mul_massS_le_inv_pow_mul_total_mass
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:37:43.664836+00:00
-- url     : https://prove2.me/theorems/cc401b76-00f3-5011-a30c-22f43ad626e2
-- title:
--   Pf: sum wt mul mass S le inv pow mul total mass
-- statement:
--   The Pf construction uses the sum wt mul mass S le inv pow mul total mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGDictPf.lean#L232-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGDictPf.lean#L232-L263

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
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
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.NGDict
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}

theorem Formalism.L2.SG.Pf.sum_wt_mul_massS_le_inv_pow_mul_total_mass {k : ℕ} {R : Reps P} {d0 : Datum P} (hC1 : MassBoundLevelSets k R d0) (hH : 1 ≤ P.Hp) (Ds : Finset R.RD)
    (off : ∀ d : R.RD, d ∉ Ds → R.RT d.1 = ∅) (summ : ∀ d : R.RD, Summable (fun t : R.RT d.1 => mu P t.1))
    (β : ℕ) (hβ : 1 ≤ β) (S : Term V M r → Prop) (h : ∀ (d : Datum P), ∀ t ∈ R.RT d, S t → be H t = β) :
    ∑ d : Ds, Datum.wt d0 d.1.1 * massS R d.1.1 S ≤
      A1 P * ((β : ℝ) ^ (k - 1))⁻¹ * ∑ d : Ds, Datum.wt d0 d.1.1 * ∑' t : R.RT d.1.1, mu P t.1 := by sorry
