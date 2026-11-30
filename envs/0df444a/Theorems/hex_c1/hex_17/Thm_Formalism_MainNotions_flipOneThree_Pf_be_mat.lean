-- Prove2me | Theorems.hex_c1.hex_17.Thm_Formalism_MainNotions_flipOneThree_Pf_be_mat
-- name    : Formalism.MainNotions.flipOneThree.Pf.be_mat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:58:49.335962+00:00
-- url     : https://prove2.me/theorems/c117bc04-5817-50e7-9162-5d767e50a8e5
-- title:
--   Pf: be mat
-- statement:
--   The Pf construction uses the be mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorsLEOfFintype.lean#L125-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorsLEOfFintype.lean#L125-L141

import Definitions.hex_a1.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudBoundOfPropAndWeylDimension
import Definitions.hex_76.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NLeDAll
import Definitions.hex_c8.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoSumBoundOfMapsSplitting
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
import Definitions.hex_f0.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfFintype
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
variable {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)

theorem Formalism.MainNotions.flipOneThree.Pf.be_mat {α β γ δ : Type*} [Fintype β] [Fintype γ] (u : β → Vsp R.Kf lam0)
    (v : γ → Module.Dual R.Kf (Vsp R.Kf lam0)) (G : Matrix β γ R.O)
    (hG : ∀ k k', be p 1 lam0 (u k) (v k') = algebraMap R.O R.Kf (G k k')) (P : Matrix α β R.O) (Q : Matrix γ δ R.O)
    (i : α) (l : δ) :
    be p 1 lam0 (∑ k, algebraMap R.O R.Kf (P i k) • u k) (∑ k', Q k' l • v k') =
      algebraMap R.O R.Kf ((P * G * Q) i l) := by sorry
