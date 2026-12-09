-- Prove2me | Theorems.hex_5b.hex_3e.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_congr_sg
-- name    : Formalism.MainNotions.ColumnSystems.Pf.IsFac.congr_sg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:02:21.960628+00:00
-- url     : https://prove2.me/theorems/5b3eedff-0f9c-5baa-9744-62bbeba4c6da
-- title:
--   Is Fac: congr sg
-- statement:
--   The Is Fac construction uses the congr sg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IdentityLiftWeightedHomog.lean#L177-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IdentityLiftWeightedHomog.lean#L177-L189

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
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]

theorem Formalism.MainNotions.ColumnSystems.Pf.IsFac.congr_sg {w : O} {f sg sg' : RHH O X} {o : ℕ} (h : IsFac w f o sg) (h' : InWj w (sg - sg') 1)
    (hi : InA sg') : IsFac w f o sg' := by sorry
