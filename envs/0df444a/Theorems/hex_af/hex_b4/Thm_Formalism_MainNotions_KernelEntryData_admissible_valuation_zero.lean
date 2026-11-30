-- Prove2me | Theorems.hex_af.hex_b4.Thm_Formalism_MainNotions_KernelEntryData_admissible_valuation_zero
-- name    : Formalism.MainNotions.KernelEntryData.admissible_valuation_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:07:44.522131+00:00
-- url     : https://prove2.me/theorems/afb455a6-0b96-4f46-93f9-77496ab6cd47
-- title:
--   Kernel Entry Data: admissible valuation zero
-- statement:
--   The Kernel Entry Data construction uses the admissible valuation zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L666-L684
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L666-L684

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KernelEntryData
open Formalism.BasicNotions Formalism.MainNotions.G Finset
variable {p : ℕ} [Fact p.Prime] (X : FormalGroupSystem.Sys p)

theorem Formalism.MainNotions.KernelEntryData.admissible_valuation_zero (D : Formalism.BasicNotions.D7) (Y : FormalGroupSystem.Pend X) (h : KernelSecondLevelBound D X Y) :
    ∀ j < X.mm, ∀ (La : X.Lt j) (c' : X.Lv.comp (j + 1)) (L' L'' : (X.Pj (j + 1)).Tup),
    (X.Pj j).IsLatTup La.2 → (X.Pj (j + 1)).IsLatTup L' → (∀ v', L'' v' = L' v') →
    ∃ φ : Y.Frm j La (c', L''), ∀ (f : MvPowerSeries (X.ZA j) Y.Kc) (g : ℝ),
      (∀ (I : X.ColCh j) (n : X.FrI j →₀ ℕ),
        Y.geC (MvPolynomial.coeff n (FormalGroupSystem.applyD (X.PI j I (fun _ => 0)) f)) g) →
      ∀ G ∈ (X.Pj j).HtupW La.2, Y.inLatC (j + 1) g L'
        ((∏ v : X.Pl, (p : X.G.Kf) ^ (FormalGroupSystem.Nprime (X.G.P.lam0 v) (X.w v) (j + 1) 0)) •
          Y.kerF j La (c', L'') (FormalGroupSystem.linSub (Y.bc j La (c', L'') φ) f) G) := by sorry
