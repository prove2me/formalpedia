-- Prove2me | Theorems.hex_b8.hex_2a.Thm_Formalism_L2_G_Cmp_zAt_tr
-- name    : Formalism.L2.G.Cmp.zAt_tr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:36:11.343312+00:00
-- url     : https://prove2.me/theorems/b82a598e-2cb5-54a7-89fc-b8b99ca29dca
-- title:
--   Cmp: z At tr
-- statement:
--   The Cmp construction uses the z At tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MapNatActR.lean#L100-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MapNatActR.lean#L100-L121

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_ef.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MapNatActR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.L2.Forms MvPolynomial Matrix
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
variable {Tau : Type} [Fintype Tau] {n : ℕ}

theorem Formalism.L2.G.Cmp.zAt_tr (h : P.m + 1 = n) (pos : (Σ v : Fin P.nV, Fin (P.n' v)) ≃ Tau) (M g : Tau → GL (Fin n) ℂ)
    (y y' : Tau → Matrix (Fin n) (Fin n) ℂ) (hy : ∀ τ, y' τ = (g τ : Matrix (Fin n) (Fin n) ℂ) * y τ)
    (v : Fin P.nV) (s : Fin (P.n' v)) :
    zAt P h pos (fun τ => (M τ : Matrix (Fin n) (Fin n) ℂ)) y' v s =
      (hAt P h pos M g v s : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ) *
        zAt P h pos (fun τ => (M τ : Matrix (Fin n) (Fin n) ℂ)) y v s := by sorry
