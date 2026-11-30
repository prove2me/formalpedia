-- Prove2me | Theorems.hex_a7.hex_58.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_smulO
-- name    : Formalism.RepresentationBoundsCohomology.JW.SpPhi.smulO
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:48:05.122727+00:00
-- url     : https://prove2.me/theorems/a7585894-f70b-5a66-8415-441d11dec2d1
-- title:
--   Sp Phi: smul O
-- statement:
--   The Sp Phi construction uses the smul O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/QPowInj.lean#L78-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/QPowInj.lean#L78-L92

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

theorem Formalism.RepresentationBoundsCohomology.JW.SpPhi.smulO (φs : As →+* As) (hφs : ∀ a i, jS (φs a) i = S.φ (jS a (pr i)))
    {b : Fin r → ι → D} (hb : BasisN W jS b) {z : ι → D} (o : O) (h : SpPhi W jS b z) :
    SpPhi W jS b ((fun _ => algebraMap O A o : ι → A) • z) := by sorry
