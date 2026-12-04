-- Prove2me | Theorems.hex_ad.hex_10.Thm_Formalism_IndefR_Fin_SplitChar_exists_splitIdem_D
-- name    : Formalism.IndefR.Fin.SplitChar.exists_splitIdem_D
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:57:12.247891+00:00
-- url     : https://prove2.me/theorems/ad10772a-afd5-54d0-b38b-068a10da860b
-- title:
--   Split Char: exists split Idem D
-- statement:
--   The Split Char construction uses the exists split Idem D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SplitChar.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SplitChar.lean#L40-L43

import Definitions.hex_61.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_StdCharExists
import Definitions.hex_30.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_PublishedAut
import Definitions.hex_75.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsGADet
import Definitions.hex_d4.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSum
import Definitions.hex_25.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction
  IsDedekindDomain NumberField Formalism.IndefR.DeterminantProjection Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin
open Formalism.IndefR.Fin.SplitChar

theorem Formalism.IndefR.Fin.SplitChar.exists_splitIdem_D (D : D7) : ∃ e, IsSplitIdem D e := by sorry
