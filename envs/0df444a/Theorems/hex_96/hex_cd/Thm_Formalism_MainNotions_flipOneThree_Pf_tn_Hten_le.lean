-- Prove2me | Theorems.hex_96.hex_cd.Thm_Formalism_MainNotions_flipOneThree_Pf_tn_Hten_le
-- name    : Formalism.MainNotions.flipOneThree.Pf.tn_Hten_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:03:47.382419+00:00
-- url     : https://prove2.me/theorems/96cd52e8-5beb-530d-a0d8-b63455222cf8
-- title:
--   Pf: tn Hten le
-- statement:
--   The Pf construction uses the tn Hten le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/Tensor.lean#L165-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/Tensor.lean#L165-L183

import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.tn_Hten_le {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {n' m : ℕ}
    (lam0 : Fin n' → Fin (m + 1) → ℤ) (hDom : IsDominant lam0) (Λ : Fin n' → Submodule O (Fin (m + 1) → Kf))
    (hΛ : ∀ s, IsLattice O (Λ s)) (P : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf)
    (hP : P ∈ Hten O lam0 Λ) : P ∈ Vsp Kf lam0 := by sorry
