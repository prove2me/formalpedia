-- Prove2me | Theorems.hex_ce.hex_9a.Thm_Formalism_MainNotions_ColumnSystems_Pf_monomial_in_algebra
-- name    : Formalism.MainNotions.ColumnSystems.Pf.monomial_in_algebra
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T05:08:40.519855+00:00
-- url     : https://prove2.me/theorems/ce9a18bc-b860-5d5e-ba53-ee2e918ca5e9
-- title:
--   Pf: monomial in algebra
-- statement:
--   The Pf construction uses the monomial in algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialWeightedHomogeneous.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialWeightedHomogeneous.lean#L24-L30

import Definitions.hex_7d.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NdHomSingle
import Definitions.hex_da.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_PreDef
import Definitions.hex_4f.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialWeightedHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {X : Loc} {O : Type} [CommRing O] [IsDomain O]

theorem Formalism.MainNotions.ColumnSystems.Pf.monomial_in_algebra (M : MonH X) : InA (monomial M (1 : KK O) : RHH O X) := by sorry
