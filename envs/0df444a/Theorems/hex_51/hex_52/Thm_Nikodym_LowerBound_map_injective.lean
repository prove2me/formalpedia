-- Prove2me | Theorems.hex_51.hex_52.Thm_Nikodym_LowerBound_map_injective
-- name    : Nikodym.LowerBound.map_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:31:32.796559+00:00
-- url     : https://prove2.me/theorems/5152923d-0dff-5e58-a3d9-b64882280049
-- title:
--   Lower Bound: map injective
-- statement:
--   Blueprint TR1: `I ↦ I.map ι` is injective.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L202-L205
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L202-L205

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')

theorem Nikodym.LowerBound.map_injective :
    Function.Injective
      (Ideal.map ι : Ideal (MvPolynomial (Fin d) K) → Ideal (MvPolynomial (Fin d) K')) := by sorry
