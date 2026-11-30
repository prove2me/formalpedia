-- Prove2me | Theorems.hex_9a.hex_8b.Thm_Formalism_MainNotions_J_family_rank_eq_of_scalars
-- name    : Formalism.MainNotions.J.family_rank_eq_of_scalars
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:03:17.109164+00:00
-- url     : https://prove2.me/theorems/9a8bb324-96e4-599a-86f4-6609e5850b21
-- title:
--   J: family rank eq of scalars
-- statement:
--   The J construction uses the family rank eq of scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVb.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/NandDIVb.lean#L58-L66

import Definitions.hex_49.hex_e4.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVa
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_66.hex_69.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions

theorem Formalism.MainNotions.J.family_rank_eq_of_scalars {eps : ℝ} (Fm : FamP eps)
    (h : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, RankMj (Fm.D x i) ∧ Formalism.MainNotions.SumRepresentations.Conclusion42 (Fm.D x i) ∧
      Rows.IsotInternal (Fm.D x i).what₂ ∧ LocEachLift (Fm.D x i) ∧ Formalism.MainNotions.TwistedPlaces.adm3 (Fm.L x i)) : SmallLevelRankEq Fm := by sorry
