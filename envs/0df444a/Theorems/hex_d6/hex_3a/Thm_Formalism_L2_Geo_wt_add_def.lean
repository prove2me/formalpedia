-- Prove2me | Theorems.hex_d6.hex_3a.Thm_Formalism_L2_Geo_wt_add_def
-- name    : Formalism.L2.Geo.wt_add_def
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:34:40.632102+00:00
-- url     : https://prove2.me/theorems/d63a609a-abd8-5d0b-911c-db8dd1d96e72
-- title:
--   Geo: wt add def
-- statement:
--   The Geo construction uses the wt add def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/InstAddCommSemigroupWt.lean#L50-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/InstAddCommSemigroupWt.lean#L50-L50

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_47.hex_ee.Def_Formalism_LocalToGlobal_LatticeGeometry_ArVolEqOfNef
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_a7.hex_6c.Def_Formalism_LocalToGlobal_LatticeGeometry_InstAddCommSemigroupWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {j : ℕ}

theorem Formalism.L2.Geo.wt_add_def (w w' : WeightFamilies.Wt D j) : w + w' = WeightAlgebra.wadd w w' := by sorry
