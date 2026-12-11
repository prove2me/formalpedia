-- Prove2me | Theorems.hex_84.hex_32.Thm_Formalism_MainNotions_ColumnSystems_Pf_algebra_prod_pow_mem
-- name    : Formalism.MainNotions.ColumnSystems.Pf.algebra_prod_pow_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T05:45:24.278479+00:00
-- url     : https://prove2.me/theorems/8432ed7f-2c92-5a5e-bd89-5fba1c37ae34
-- title:
--   Pf: algebra prod pow mem
-- statement:
--   The Pf construction uses the algebra prod pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialWeightedHomogeneous.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialWeightedHomogeneous.lean#L36-L40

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

theorem Formalism.MainNotions.ColumnSystems.Pf.algebra_prod_pow_mem {κ : Type} (s : Finset κ) (P : κ → RHH O X) (n : κ → ℕ) (h : ∀ a ∈ s, InA (P a)) :
    InA (∏ a ∈ s, P a ^ n a) := by sorry
