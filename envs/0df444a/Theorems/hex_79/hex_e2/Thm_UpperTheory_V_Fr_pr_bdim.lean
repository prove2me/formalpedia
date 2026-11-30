-- Prove2me | Theorems.hex_79.hex_e2.Thm_UpperTheory_V_Fr_pr_bdim
-- name    : UpperTheory.V.Fr.pr_bdim
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:55:42.103188+00:00
-- url     : https://prove2.me/theorems/79e2985a-5f8f-596b-88a5-00e6735110f8
-- title:
--   Fr: pr bdim
-- statement:
--   The Fr construction uses the pr bdim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/PrBdim.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/PrBdim.lean#L45-L51

import Definitions.hex_79.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PresDefs
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Sym2.Order
import Definitions.hex_23.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrBdim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.pr_bdim :
    ∀ (K : Type) [Field K] (n : ℕ) (g : GL (Fin n) K), 2 * Module.finrank K (bor g) = n * (n + 1) := by sorry
