-- Prove2me | Theorems.hex_78.hex_b8.Thm_Formalism_RepresentationBoundsCohomology_JW_lc_vecMul
-- name    : Formalism.RepresentationBoundsCohomology.JW.lc_vecMul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:22:51.962657+00:00
-- url     : https://prove2.me/theorems/78b83e7d-3d01-4f50-9f47-403c248e6a22
-- title:
--   JW: lc vec Mul
-- statement:
--   The JW construction uses the lc vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/OneAddPowSubOne.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/OneAddPowSubOne.lean#L72-L77

import Definitions.hex_8c.hex_0d.Def_Formalism_WachLatticeTwists_DenseTopActions_Statement
import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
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
variable {A : Type} [CommRing A] {ι : Type} {D : Type} [AddCommGroup D] [Module A D]
  {As : Type} [CommRing As]

theorem Formalism.RepresentationBoundsCohomology.JW.lc_vecMul (jS : As →+* (ι → A)) {r : ℕ} (b : Fin r → ι → D) (v : Fin r → As)
    (Mx : Matrix (Fin r) (Fin r) As) :
    lc jS b (v ᵥ* Mx) = lc jS (fun l => lc jS b (Mx l)) v := by sorry
