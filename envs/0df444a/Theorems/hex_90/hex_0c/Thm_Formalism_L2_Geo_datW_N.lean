-- Prove2me | Theorems.hex_90.hex_0c.Thm_Formalism_L2_Geo_datW_N
-- name    : Formalism.L2.Geo.datW_N
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:32:33.646932+00:00
-- url     : https://prove2.me/theorems/900cc062-7735-57c2-b397-afefe4cbb06f
-- title:
--   Geo: dat W N
-- statement:
--   The Geo construction uses the dat W N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/DegFlLApply.lean#L73-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/DegFlLApply.lean#L73-L75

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

theorem Formalism.L2.Geo.datW_N (D : D7) {Lev : Type} (κ : Lev) (j : ℕ) : (datW D κ j).N = D.R.r := by sorry
