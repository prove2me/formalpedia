-- Prove2me | Theorems.hex_7f.hex_81.Thm_Formalism_BasicNotions_RowSide_kapOf_pos
-- name    : Formalism.BasicNotions.RowSide.kapOf_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:52:27.812695+00:00
-- url     : https://prove2.me/theorems/7f81c0f0-4e43-451b-8243-72b8c95fb696
-- title:
--   Row Side: kap Of pos
-- statement:
--   The Row Side construction uses the kap Of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataKap.lean#L172-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataKap.lean#L172-L176

import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open scoped BigOperators
open Formalism.BasicNotions.RowSide
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] (S : RowSide D EE)

theorem Formalism.BasicNotions.RowSide.kapOf_pos {n : ℕ} (ty : Fin n → D.what₂.FT) : 0 < S.kapOf ty := by sorry
