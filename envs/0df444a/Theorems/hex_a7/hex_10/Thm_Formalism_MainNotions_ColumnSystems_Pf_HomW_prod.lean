-- Prove2me | Theorems.hex_a7.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_prod
-- name    : Formalism.MainNotions.ColumnSystems.Pf.HomW.prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:19:57.695879+00:00
-- url     : https://prove2.me/theorems/a710a45b-99e4-5b24-9cf6-d11c68f19a10
-- title:
--   Hom W: prod
-- statement:
--   The Hom W construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/YcondFactor.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/YcondFactor.lean#L48-L55

import Definitions.hex_3e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCoreDef
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_7c.hex_74.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_YcondFactor
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_prod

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

theorem Formalism.MainNotions.ColumnSystems.Pf.HomW.prod {φ : MonH X →+ ℕ} {κ : Type} (s : Finset κ) (d : κ → ℕ) (P : κ → RHH O X)
    (h : ∀ a ∈ s, HomW φ (d a) (P a)) : HomW φ (∑ a ∈ s, d a) (∏ a ∈ s, P a) := by sorry
