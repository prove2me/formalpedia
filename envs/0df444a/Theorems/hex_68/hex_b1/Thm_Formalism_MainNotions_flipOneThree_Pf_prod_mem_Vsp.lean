-- Prove2me | Theorems.hex_68.hex_b1.Thm_Formalism_MainNotions_flipOneThree_Pf_prod_mem_Vsp
-- name    : Formalism.MainNotions.flipOneThree.Pf.prod_mem_Vsp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:52:57.997045+00:00
-- url     : https://prove2.me/theorems/68b1457b-924f-5523-938c-9ab8c36170bd
-- title:
--   Pf: prod mem Vsp
-- statement:
--   The Pf construction uses the prod mem Vsp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ProdMemHten.lean#L45-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ProdMemHten.lean#L45-L55

import Definitions.hex_0f.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
import Definitions.hex_00.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ProdMemHten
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {Kf : Type} [Field Kf] {n' m : ℕ}
variable {O : Type} [CommRing O] [Algebra O Kf]

theorem Formalism.MainNotions.flipOneThree.Pf.prod_mem_Vsp (X : Fin n' → Fin (m + 1) → ℤ) (hX : IsDominant X)
    (gs : Fin n' → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hgs : ∀ s, IsUnit (gs s).det)
    (f : Fin n' → MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf)
    (hf : ∀ s, ((1 : Kf) ^ (lamAt X s 0)) • f s ∈ H0 O m (lamAt X s) (colSpan O (gs s * lb_D _ 1 1))) :
    ∏ s, blockEmb Kf s (f s) ∈ Vsp Kf X := by sorry
