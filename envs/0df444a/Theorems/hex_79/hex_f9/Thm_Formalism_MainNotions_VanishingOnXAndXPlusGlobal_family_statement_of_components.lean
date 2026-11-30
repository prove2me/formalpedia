-- Prove2me | Theorems.hex_79.hex_f9.Thm_Formalism_MainNotions_VanishingOnXAndXPlusGlobal_family_statement_of_components
-- name    : Formalism.MainNotions.VanishingOnXAndXPlusGlobal.family_statement_of_components
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:09:32.688269+00:00
-- url     : https://prove2.me/theorems/79f91fb3-0eda-55e5-9a74-a259f1a58717
-- title:
--   Vanishing On XAnd XPlus Global: family statement of components
-- statement:
--   The Vanishing On XAnd XPlus Global construction uses the family statement of components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GlobalAssemblyOfStatements.lean#L125-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GlobalAssemblyOfStatements.lean#L125-L131

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.VanishingOnXAndXPlusGlobal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)

theorem Formalism.MainNotions.VanishingOnXAndXPlusGlobal.family_statement_of_components (h0 : FamilyFormulaStatement Fm) (h1 : PeriodFamilyStatement Fm) (h2 : DeterminantValueFamily Fm) (h3 : FlatLineDegreeFamilyStatement Fm) (h4 : LiftNormFamilyStatement Fm)
    (h5 : DegreeBoundFamilyStatement Fm) : KudlaFamilyStatement Fm := by sorry
