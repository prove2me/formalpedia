-- Prove2me | Theorems.hex_83.hex_64.Thm_GlobalTheory_ModelSecExt_app_injective
-- name    : GlobalTheory.ModelSecExt.app_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:39:36.593055+00:00
-- url     : https://prove2.me/theorems/8364c997-b510-5791-8f12-264756754b35
-- title:
--   Model Sec Ext: app injective
-- statement:
--   The Model Sec Ext construction uses the app injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroLocusSectionPullbackExtends.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroLocusSectionPullbackExtends.lean#L36-L48

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulSecNonzeroOnSpecialFibre
import Definitions.hex_36.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeight
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroLocusSectionPullbackExtends
import Theorems.hex_30.hex_c1.Thm_GlobalTheory_PrimSec_app_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ModelSecExt
open GlobalTheory.PrimSec GlobalTheory.AbLaw
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.ModelSecExt.app_injective (M : TrueGeo.Model Y) (W : M.X.Opens) : Function.Injective (M.j.app W).hom := by sorry
