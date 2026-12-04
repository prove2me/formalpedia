-- Prove2me | Theorems.hex_68.hex_be.Thm_Formalism_L2_Col_rhoK_scalar
-- name    : Formalism.L2.Col.rhoK_scalar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:53:40.153513+00:00
-- url     : https://prove2.me/theorems/68be0537-f25a-5675-9486-9678c8478dd7
-- title:
--   Col: rho K scalar
-- statement:
--   The Col construction uses the rho K scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L133-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L133-L143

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

theorem Formalism.L2.Col.rhoK_scalar (lam : DomWeight n) (t : Kˣ) :
    rhoK (oneW lam) (fun _ => brpSc K t) = ((t : K) ^ wsum lam) • (1 : Module.End K (VV K (oneW lam))) := by sorry
