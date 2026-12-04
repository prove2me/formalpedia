-- Prove2me | Theorems.hex_8b.hex_c4.Thm_GlobalTheory_DefLiftHecke_ext_level
-- name    : GlobalTheory.DefLiftHecke.ext_level
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:32:49.578288+00:00
-- url     : https://prove2.me/theorems/8bc4e631-7bc4-5638-be6f-baa8de3583d9
-- title:
--   Def Lift Hecke: ext level
-- statement:
--   The Def Lift Hecke construction uses the ext level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaLiftGoodProjectorIntertwinesMatchedHecke.lean#L166-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaLiftGoodProjectorIntertwinesMatchedHecke.lean#L166-L173

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_fd.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaIntegralVacuumIntertwinesSphericalHecke
import Definitions.hex_f7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatum
import Definitions.hex_51.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevelsStatement
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Definitions.hex_8b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnThetaDefinite
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicitySpaceEqZeroOfApplyNonzeroTensorZero
import Definitions.hex_12.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftGoodProjectorIntertwinesMatchedHecke
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace ComplexOrder
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DefLiftHecke
variable {D : D7}

theorem GlobalTheory.DefLiftHecke.ext_level {V : HSp D} (c : CoefA V) (hc : c.Is) {β : GL (Fin V.rank) (Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
    {f : Bridge.Gf V → c.W}
    (hf : f ∈ Bridge.AdForms (W := c.W) (Bridge.ratF V) (c.ρ.comp (GQ V).subtype) (levEnv V β L).J (levEnv V β L).χ)
    {k : GA D V} (hk : k ∈ levG V β (flag1L L)) (h1 : levChi V β (flag1L L) k = 1) (h : GA D V) :
    c.ext f (h * k) = c.ext f h := by sorry
