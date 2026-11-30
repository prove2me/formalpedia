-- Prove2me | Theorems.hex_7e.hex_c3.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_smulAs
-- name    : Formalism.RepresentationBoundsCohomology.JW.SpPhi.smulAs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:05:07.157496+00:00
-- url     : https://prove2.me/theorems/7ec354f0-7fb9-4750-9670-178a704f4633
-- title:
--   Sp Phi: smul As
-- statement:
--   The Sp Phi construction uses the smul As property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/QPowInj.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/QPowInj.lean#L65-L68

import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
import Definitions.hex_f7.hex_f6.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_QPowInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JW
open Matrix Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {S : HidaSetting O A} {ι : Type}
  {pr : Equiv.Perm ι} {D : Type} [AddCommGroup D] [Module A D] [Module O D] [IsScalarTower O A D]
  {W : NData S ι pr D} {As : Type} [CommRing As] {jS : As →+* (ι → A)} {r : ℕ}

theorem Formalism.RepresentationBoundsCohomology.JW.SpPhi.smulAs {b : Fin r → ι → D} {z : ι → D} (a : As) (h : SpPhi W jS b z) :
    SpPhi W jS b (jS a • z) := by sorry
