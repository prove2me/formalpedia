-- Prove2me | Theorems.hex_7f.hex_f9.Thm_Formalism_BasicNotions_SharpLatticeBound_iff_def
-- name    : Formalism.BasicNotions.SharpLatticeBound.iff_def
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:11:30.458639+00:00
-- url     : https://prove2.me/theorems/7ff9da87-fa0b-5a2b-bf9b-3c7e6d96f575
-- title:
--   Sharp Lattice Bound: iff def
-- statement:
--   The Sharp Lattice Bound construction uses the iff def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataKap.lean#L235-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataKap.lean#L235-L236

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

theorem Formalism.BasicNotions.SharpLatticeBound.iff_def {D : D7} (hn : 0 < D.what₂.Drows) : (∃ kap, SharpLatticeBound D kap) ↔ SharpLatticeBoundForNumber D := by sorry
