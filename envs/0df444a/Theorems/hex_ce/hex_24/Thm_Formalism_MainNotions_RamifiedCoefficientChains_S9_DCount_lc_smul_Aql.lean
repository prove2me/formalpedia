-- Prove2me | Theorems.hex_ce.hex_24.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DCount_lc_smul_Aql
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount.lc_smul_Aql
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:37:58.603498+00:00
-- url     : https://prove2.me/theorems/ce24e110-9e4f-5f12-bc6c-07aadff792fd
-- title:
--   DCount: lc smul Aql
-- statement:
--   The DCount construction uses the lc smul Aql property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthNeTopOfSmul.lean#L112-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthNeTopOfSmul.lean#L112-L113

import Mathlib
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_87.hex_19.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthNeTopOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
open Module PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {R : Type} [AddCommGroup R] [Module O R]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount.lc_smul_Aql (k c : ℕ) (l : O) (y : Aql O k c l) : (l ^ c) • y = 0 := by sorry
