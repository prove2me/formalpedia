-- Prove2me | Theorems.hex_bf.hex_5f.Thm_Formalism_MainNotions_ColumnSystems_Pf_cth_gen
-- name    : Formalism.MainNotions.ColumnSystems.Pf.cth_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:05:12.039713+00:00
-- url     : https://prove2.me/theorems/bf5f773a-a541-5367-b6b7-3ece3cab410d
-- title:
--   Pf: cth gen
-- statement:
--   The Pf construction uses the cth gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/OtherEFree.lean#L26-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/OtherEFree.lean#L26-L170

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

theorem Formalism.MainNotions.ColumnSystems.Pf.cth_gen (D7 : Formalism.BasicNotions.D7) {D : BlockData N} (hT : TieOK D) {thr thr' : Fin D.T.q → WithTop ℤ} (n : ℕ)
    (hthr : ∀ k, thr k + ((n : ℤ) : WithTop ℤ) ≤ thr' k) (v : BVar N r D.T.t) (hv : OddV D v)
    {j : Fin D.T.t → ℕ} {jp : ℕ} (hL : D.LevelOK j jp)
    {y : MvPolynomial (Fin N × Fin r) (KK O)} (hy : y ∈ YjtZ O (r := r) (D.lettersAt j jp) D.T.J thr)
    {g : MvPolynomial (BVar N r D.T.t) (KK O)} (hg : g ∈ XiPolZ O N r D.T.t (D.B - jp)) :
    cth v n ((∏ i, D.Ehat O (r := r) i ^ j i) * tailP O r D jp y g) ∈ SSt O r D thr' := by sorry
