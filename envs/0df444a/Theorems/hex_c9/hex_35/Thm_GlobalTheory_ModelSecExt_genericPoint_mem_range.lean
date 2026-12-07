-- Prove2me | Theorems.hex_c9.hex_35.Thm_GlobalTheory_ModelSecExt_genericPoint_mem_range
-- name    : GlobalTheory.ModelSecExt.genericPoint_mem_range
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:39:54.67257+00:00
-- url     : https://prove2.me/theorems/c935d259-782a-5927-ac0b-e1bbe262b9eb
-- title:
--   Model Sec Ext: generic Point mem range
-- statement:
--   The Model Sec Ext construction uses the generic Point mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroLocusSectionPullbackExtends.lean#L19-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroLocusSectionPullbackExtends.lean#L19-L34

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulSecNonzeroOnSpecialFibre
import Definitions.hex_36.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeight
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroLocusSectionPullbackExtends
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

theorem GlobalTheory.ModelSecExt.genericPoint_mem_range (M : TrueGeo.Model Y) :
    haveI := M.ar.isIntegral; genericPoint M.X ∈ Set.range M.j := by sorry
