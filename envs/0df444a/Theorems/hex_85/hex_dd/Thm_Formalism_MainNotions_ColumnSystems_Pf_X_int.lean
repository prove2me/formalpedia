-- Prove2me | Theorems.hex_85.hex_dd.Thm_Formalism_MainNotions_ColumnSystems_Pf_X_int
-- name    : Formalism.MainNotions.ColumnSystems.Pf.X_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T17:43:48.095596+00:00
-- url     : https://prove2.me/theorems/85dd591f-730c-5cf8-ac6e-e4af191fc8dc
-- title:
--   Pf: X int
-- statement:
--   The Pf construction uses the X int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IdentityLiftWeightedHomog.lean#L78-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IdentityLiftWeightedHomog.lean#L78-L78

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {σ : Type}

theorem Formalism.MainNotions.ColumnSystems.Pf.X_int (v : σ) : (MvPolynomial.X v : MvPolynomial σ (KK O)) ∈ intSub O σ := by sorry
