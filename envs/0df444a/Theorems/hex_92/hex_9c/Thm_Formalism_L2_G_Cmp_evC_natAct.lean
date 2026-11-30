-- Prove2me | Theorems.hex_92.hex_9c.Thm_Formalism_L2_G_Cmp_evC_natAct
-- name    : Formalism.L2.G.Cmp.evC_natAct
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:56:29.127044+00:00
-- url     : https://prove2.me/theorems/929c266b-256d-4773-b0b1-689a286248fd
-- title:
--   Cmp: ev C nat Act
-- statement:
--   The Cmp construction uses the ev C nat Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MapNatActR.lean#L123-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MapNatActR.lean#L123-L160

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

theorem Formalism.L2.G.Cmp.evC_natAct (h : P.m + 1 = n) (pos : (Σ v : Fin P.nV, Fin (P.n' v)) ≃ Tau) (G : Tau → Matrix (Fin n) (Fin n) ℂ)
    (M g : Tau → GL (Fin n) ℂ) (y y' : Frames G) (hy : IsTr (fun τ => (g τ : Matrix (Fin n) (Fin n) ℂ)) y y') (Q : XR P ℂ) :
    evC P h pos G (fun τ => (M τ : Matrix (Fin n) (Fin n) ℂ)) (natActR P ℂ (hAt P h pos M g) Q) y' =
      evC P h pos G (fun τ => (M τ : Matrix (Fin n) (Fin n) ℂ)) Q y := by sorry
