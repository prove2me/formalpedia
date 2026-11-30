-- Prove2me | Theorems.hex_d2.hex_61.Thm_UpperTheory_V_AlgebraTools_lag_ne_zero
-- name    : UpperTheory.V.AlgebraTools.lag_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:07:53.113394+00:00
-- url     : https://prove2.me/theorems/d261fc6d-6f0a-596e-86a1-2b40ae4529ec
-- title:
--   Algebra Tools: lag ne zero
-- statement:
--   The Algebra Tools construction uses the lag ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/LagNeZero.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/LagNeZero.lean#L41-L51

import Definitions.hex_f4.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_EqLagIff
import Definitions.hex_a1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LagMap
import Definitions.hex_97.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LagNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.lag_ne_zero :
    ∀ {R : Type} [CommRing R] [IsLocalRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → R) (P : Matrix ι ι R), (∀ i j, i ≠ j → IsUnit (a i - a j)) → P.charpoly.map (residue R) = ∏ i, (X - C (residue R (a i))) → ∀ i, lag a P i ≠ 0 := by sorry
