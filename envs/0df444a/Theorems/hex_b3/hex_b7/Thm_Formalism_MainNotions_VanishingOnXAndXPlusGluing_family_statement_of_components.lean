-- Prove2me | Theorems.hex_b3.hex_b7.Thm_Formalism_MainNotions_VanishingOnXAndXPlusGluing_family_statement_of_components
-- name    : Formalism.MainNotions.VanishingOnXAndXPlusGluing.family_statement_of_components
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:09:37.504529+00:00
-- url     : https://prove2.me/theorems/b3b7da71-ae22-5546-9db8-6cd431216836
-- title:
--   Vanishing On XAnd XPlus Gluing: family statement of components
-- statement:
--   The Vanishing On XAnd XPlus Gluing construction uses the family statement of components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GluingLemmasAndTheorems.lean#L130-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GluingLemmasAndTheorems.lean#L130-L133

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.VanishingOnXAndXPlusGluing
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.VanishingOnXAndXPlusGluing.family_statement_of_components {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h0 : FamilyGluingBaseStatement Fm) (h1 : PeriodFamilyStatement Fm) (h2 : DeterminantValueFamily Fm)
    (hA2 : ConditionalFamilyDefiniteRank Fm) (h3 : FlatLineDegreeFamilyStatement Fm) (hA3 : ConditionalFamilyHyperplaneRank Fm) (h4 : LiftNormFamilyStatement Fm) : KudlaFamilyStatement Fm ∧ ConditionalFamilyDefiniteComplementAndPairRank Fm := by sorry
