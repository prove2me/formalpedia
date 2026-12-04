-- Prove2me | Theorems.hex_7d.hex_aa.Thm_Formalism_L2_Col_brp_detTwK_scalar
-- name    : Formalism.L2.Col.brp_detTwK_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:51:45.227792+00:00
-- url     : https://prove2.me/theorems/7daa2e93-7009-5213-ae50-002fbfd74c4f
-- title:
--   Col: brp det Tw K scalar
-- statement:
--   The Col construction uses the brp det Tw K scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L125-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L125-L131

import Mathlib
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable (K : Type) [Field K] {n : ℕ}

theorem Formalism.L2.Col.brp_detTwK_scalar (lam : DomWeight n) (t : Kˣ) :
    detTwK (oneW lam) (fun _ : Unit => brpSc K t) = (t : K) ^ ((n : ℤ) * lam.detShift) := by sorry
