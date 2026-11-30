-- Prove2me | Theorems.hex_70.hex_70.Thm_ReciprocityTheory_PGsh_Lat_v_det_eq_one_of_integral
-- name    : ReciprocityTheory.PGsh.Lat.v_det_eq_one_of_integral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:05:53.756281+00:00
-- url     : https://prove2.me/theorems/7070ed69-96a1-4a42-9ae1-dc909f29144b
-- title:
--   Lat: v det eq one of integral
-- statement:
--   The Lat construction uses the v det eq one of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/VDetEqOneOfIntegral.lean#L88-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/VDetEqOneOfIntegral.lean#L88-L94

import Mathlib
import Definitions.hex_9f.hex_46.Def_ReciprocityTheory_DualLattices_NearIdentityColengthStatement
import Definitions.hex_0c.hex_fe.Def_ReciprocityTheory_DualLattices_VDetEqOneOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.PGsh
open Matrix
open ReciprocityTheory.PGsh.Lat
variable {K : Type} [Field K] {v : Valuation K NNReal} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ReciprocityTheory.PGsh.Lat.v_det_eq_one_of_integral {U V : Matrix ι ι K} (hU : IsIntegralMat v U)
    (hV : IsIntegralMat v V) (hUV : U * V = 1) : v U.det = 1 := by sorry
