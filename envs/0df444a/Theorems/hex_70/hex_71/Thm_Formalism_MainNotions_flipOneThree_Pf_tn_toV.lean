-- Prove2me | Theorems.hex_70.hex_71.Thm_Formalism_MainNotions_flipOneThree_Pf_tn_toV
-- name    : Formalism.MainNotions.flipOneThree.Pf.tn_toV
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:06:43.748136+00:00
-- url     : https://prove2.me/theorems/7071d339-71ef-5ead-a2f0-9498a10fbe83
-- title:
--   Pf: tn to V
-- statement:
--   The Pf construction uses the tn to V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/Tensor.lean#L200-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/Tensor.lean#L200-L229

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
variable {Kf : Type} [Field Kf] {n' m : ℕ} (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (m + 1) → ℤ)
variable {O : Type} [CommRing O] [Algebra O Kf]

theorem Formalism.MainNotions.flipOneThree.Pf.tn_toV (M M1 M2 : Submodule O (MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf)) (hM : M = M1 * M2)
    (h1 : ∀ P ∈ M1, P ∈ Vsp Kf (topW TT lam0)) (h2 : ∀ P ∈ M2, P ∈ Vsp Kf (othW TT lam0)) :
    toV lam0 M = Pr (tnMu TT lam0) (toV (topW TT lam0) M1) (toV (othW TT lam0) M2) := by sorry
