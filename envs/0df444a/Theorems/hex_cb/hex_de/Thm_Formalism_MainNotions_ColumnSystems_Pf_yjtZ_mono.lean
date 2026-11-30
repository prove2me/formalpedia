-- Prove2me | Theorems.hex_cb.hex_de.Thm_Formalism_MainNotions_ColumnSystems_Pf_yjtZ_mono
-- name    : Formalism.MainNotions.ColumnSystems.Pf.yjtZ_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:17:39.87402+00:00
-- url     : https://prove2.me/theorems/cbde15bd-dcbd-5f18-a7a7-2a5ad0680e65
-- title:
--   Pf: yjt Z mono
-- statement:
--   The Pf construction uses the yjt Z mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/OtherEFree.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/OtherEFree.lean#L13-L15

import Definitions.hex_15.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ChainEmbInj
import Definitions.hex_e3.hex_b4.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_OtherEFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero (KK O)] {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.ColumnSystems.Pf.yjtZ_mono (LL : ChainLetters N) {q : ℕ} (J : Fin q → ℕ) {thr thr' : Fin q → WithTop ℤ} (h : ∀ k, thr k ≤ thr' k)
    {y : MvPolynomial (Fin N × Fin r) (KK O)} (hy : y ∈ YjtZ O (r := r) LL J thr) : y ∈ YjtZ O (r := r) LL J thr' := by sorry
