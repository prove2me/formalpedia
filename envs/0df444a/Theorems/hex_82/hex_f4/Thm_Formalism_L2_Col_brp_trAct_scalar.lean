-- Prove2me | Theorems.hex_82.hex_f4.Thm_Formalism_L2_Col_brp_trAct_scalar
-- name    : Formalism.L2.Col.brp_trAct_scalar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:51:49.649145+00:00
-- url     : https://prove2.me/theorems/82f4cb20-93f9-5ce0-b960-2d18d6514ff4
-- title:
--   Col: brp tr Act scalar
-- statement:
--   The Col construction uses the brp tr Act scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L90-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L90-L105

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

theorem Formalism.L2.Col.brp_trAct_scalar (lam : DomWeight n) (t : Kˣ) (F : Pol K Unit n) (hF : F ∈ VV K (oneW lam)) :
    trAct (fun _ : Unit => brpSc K t) F = (t : K) ^ (∑ i, lam.natW i) • F := by sorry
