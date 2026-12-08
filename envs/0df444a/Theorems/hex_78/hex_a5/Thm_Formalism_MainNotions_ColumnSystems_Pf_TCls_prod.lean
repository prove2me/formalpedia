-- Prove2me | Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_prod
-- name    : Formalism.MainNotions.ColumnSystems.Pf.TCls.prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T03:08:26.721381+00:00
-- url     : https://prove2.me/theorems/78a50c6b-2364-5102-b5dd-03380bb79a4e
-- title:
--   TCls: prod
-- statement:
--   The TCls construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MultidegAdd.lean#L176-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MultidegAdd.lean#L176-L190

import Definitions.hex_3c.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestRawTail1Of
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} {O : Type} [CommRing O] [IsDomain O]

theorem Formalism.MainNotions.ColumnSystems.Pf.TCls.prod {w : O} {κ : Type} (s : Finset κ) (d : κ → X.TT × Bool → ℕ) (o c : κ → ℕ) (P : κ → RHH O X)
    (hP : ∀ a ∈ s, TCls w (d a) (o a) (c a) (P a)) :
    TCls w (fun l => ∑ a ∈ s, d a l) (∑ a ∈ s, o a) (∑ a ∈ s, c a) (∏ a ∈ s, P a) := by sorry
