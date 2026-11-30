-- Prove2me | Theorems.hex_b4.hex_ea.Thm_Formalism_L2_Geo_Dat_j_le_N
-- name    : Formalism.L2.Geo.Dat.j_le_N
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:44:59.657439+00:00
-- url     : https://prove2.me/theorems/b4eae5eb-3e7a-50ab-9ff2-c7f70f769764
-- title:
--   Dat: j le N
-- statement:
--   The Dat construction uses the j le N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/DegFlLApply.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/DegFlLApply.lean#L32-L32

import Mathlib
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions MvPolynomial NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
open Formalism.L2.Geo.Dat
variable {D : D7} {Lev : Type} (w : Dat D Lev)

theorem Formalism.L2.Geo.Dat.j_le_N : w.j ≤ w.N := by sorry
