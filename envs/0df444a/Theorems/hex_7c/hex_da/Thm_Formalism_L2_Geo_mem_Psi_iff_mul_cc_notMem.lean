-- Prove2me | Theorems.hex_7c.hex_da.Thm_Formalism_L2_Geo_mem_Psi_iff_mul_cc_notMem
-- name    : Formalism.L2.Geo.mem_Psi_iff_mul_cc_notMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:32:26.003681+00:00
-- url     : https://prove2.me/theorems/7cda2350-d777-58c5-baea-3c685962d9c2
-- title:
--   Geo: mem Psi iff mul cc not Mem
-- statement:
--   The Geo construction uses the mem Psi iff mul cc not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/CmTypeMeetsConjugatePair.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/CmTypeMeetsConjugatePair.lean#L18-L22

import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism Formalism.L2 Formalism.L2.Geo

theorem Formalism.L2.Geo.mem_Psi_iff_mul_cc_notMem {φ : Formalism.HC.Frame} (g : φ.GG) :
    g ∈ φ.Psi ↔ g * φ.cc ∉ φ.Psi := by sorry
