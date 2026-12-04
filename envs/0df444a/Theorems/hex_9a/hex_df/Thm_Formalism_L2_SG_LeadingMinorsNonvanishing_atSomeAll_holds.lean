-- Prove2me | Theorems.hex_9a.hex_df.Thm_Formalism_L2_SG_LeadingMinorsNonvanishing_atSomeAll_holds
-- name    : Formalism.L2.SG.LeadingMinorsNonvanishing.atSomeAll_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:56:02.84014+00:00
-- url     : https://prove2.me/theorems/9adfc5db-6843-5fb4-9df5-e30fc3749a37
-- title:
--   Leading Minors Nonvanishing: at Some All holds
-- statement:
--   The Leading Minors Nonvanishing construction uses the at Some All holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LeadingMinors.lean#L24-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LeadingMinors.lean#L24-L48

import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_34.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellFin
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_37.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LeadingMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LatticeGluingRadicals
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LeadingMinorsNonvanishing
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.LeadingMinorsNonvanishing.atSomeAll_holds : Formalism.L2.SG.TermTieOf.AtSomeAll := by sorry
