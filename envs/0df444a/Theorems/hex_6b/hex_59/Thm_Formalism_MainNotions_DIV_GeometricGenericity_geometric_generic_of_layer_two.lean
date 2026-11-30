-- Prove2me | Theorems.hex_6b.hex_59.Thm_Formalism_MainNotions_DIV_GeometricGenericity_geometric_generic_of_layer_two
-- name    : Formalism.MainNotions.DIV.GeometricGenericity.geometric_generic_of_layer_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:18:26.101129+00:00
-- url     : https://prove2.me/theorems/6b5976bd-34a0-50da-a606-11aa613449bc
-- title:
--   Geometric Genericity: geometric generic of layer two
-- statement:
--   The Geometric Genericity construction uses the geometric generic of layer two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/GeometricGenericity.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/GeometricGenericity.lean#L47-L48

import Mathlib
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_0c.hex_bd.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_UCardChoose
import Definitions.hex_3e.hex_1e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GeoProdPow
import Definitions.hex_54.hex_ea.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GeometricGenericity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.GeometricGenericity
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.DIV.GeometricGenericity.geometric_generic_of_layer_two (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (T : Formalism.L2.NExpTied D) : ThetaNormsAndLinks.admG2 D := by sorry
