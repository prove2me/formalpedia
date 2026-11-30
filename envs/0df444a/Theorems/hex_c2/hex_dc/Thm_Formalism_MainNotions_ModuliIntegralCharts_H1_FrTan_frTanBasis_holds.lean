-- Prove2me | Theorems.hex_c2.hex_dc.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FrTan_frTanBasis_holds
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.FrTan.frTanBasis_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:26:16.235214+00:00
-- url     : https://prove2.me/theorems/c2dc4f1f-4238-5756-ace2-bf164001f16e
-- title:
--   Fr Tan: fr Tan Basis holds
-- statement:
--   The Fr Tan construction uses the fr Tan Basis holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/FrTanPf.lean#L95-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/FrTanPf.lean#L95-L148

import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_76.hex_d7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartTransportSt
import Definitions.hex_92.hex_8e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanAlg
import Definitions.hex_21.hex_e6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanPf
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.FrTan
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.FrTan.frTanBasis_holds (Xo : Moduli Dw l) (c : Coeff l) : FrTanBasisSt Xo c := by sorry
