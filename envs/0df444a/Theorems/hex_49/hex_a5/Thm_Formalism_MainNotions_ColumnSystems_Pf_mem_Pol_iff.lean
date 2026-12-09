-- Prove2me | Theorems.hex_49.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_Pol_iff
-- name    : Formalism.MainNotions.ColumnSystems.Pf.mem_Pol_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T17:43:48.860636+00:00
-- url     : https://prove2.me/theorems/49a523c0-db2d-5088-9ff0-48caaa86fec9
-- title:
--   Pf: mem Pol iff
-- statement:
--   The Pf construction uses the mem Pol iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IdentityLiftWeightedHomog.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IdentityLiftWeightedHomog.lean#L50-L60

import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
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
variable {X : Loc}
variable {K : Type} [CommRing K]

theorem Formalism.MainNotions.ColumnSystems.Pf.mem_Pol_iff {d : X.TT × Bool → ℕ} {P : MvPolynomial (VarH X) K} :
    P ∈ Pol K (ι := X.TT × Bool) (X.m + 1) d ↔ ∀ l, IsWeightedHomogeneous (wL X l) P (d l) := by sorry
