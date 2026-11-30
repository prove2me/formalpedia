-- Prove2me | Theorems.hex_96.hex_1d.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_RoundingSumAlt_Q_add_zsmul
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt.Q_add_zsmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:05:30.617707+00:00
-- url     : https://prove2.me/theorems/961d217d-bef4-5b5e-bb82-614002c8b758
-- title:
--   Rounding Sum Alt: Q add zsmul
-- statement:
--   The Rounding Sum Alt construction uses the Q add zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/RoundingSum.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/RoundingSum.lean#L39-L43

import Definitions.hex_4d.hex_61.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FramedFamilyStatement
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_de.hex_77.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RoundingSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
  {D : DegData V (maximalIdeal V)} {Q : D.toPre.X → ℤ}

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.RoundingSumAlt.Q_add_zsmul (hϖ : Irreducible ϖ) (hQ : IsQ D.toPre ϖ Q) (v b : D.toPre.X) (a : ℤ) :
    Q (v + a • b) = Q v + a * bOf D.toPre Q b v + a ^ 2 * Q b := by sorry
