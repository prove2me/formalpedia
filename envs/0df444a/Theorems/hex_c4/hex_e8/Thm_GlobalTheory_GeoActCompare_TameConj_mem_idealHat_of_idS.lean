-- Prove2me | Theorems.hex_c4.hex_e8.Thm_GlobalTheory_GeoActCompare_TameConj_mem_idealHat_of_idS
-- name    : GlobalTheory.GeoActCompare.TameConj.mem_idealHat_of_idS
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:59:50.156961+00:00
-- url     : https://prove2.me/theorems/c4e8eef3-cc33-523c-ae9c-5db7db15ef74
-- title:
--   Tame Conj: mem ideal Hat of id S
-- statement:
--   The Tame Conj construction uses the mem ideal Hat of id S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameCharacterFromProduct.lean#L43-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameCharacterFromProduct.lean#L43-L69

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProduct
import Theorems.hex_8d.hex_12.Thm_GlobalTheory_IdemSupport_finPart_cA_mem
import Theorems.hex_c8.hex_83.Thm_GlobalTheory_IdemSupport_mem_intAE_iff
import Theorems.hex_9f.hex_02.Thm_GlobalTheory_IdemSupport_parts_cA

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
open GlobalTheory GlobalTheory.GeoActCompare GlobalTheory.GeoActCompare.TameConj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (idealHat CongMod)
open GlobalTheory.IdemSupport (mem_intAE_iff parts_cA finPart_cA_mem)
variable {D : D7}

theorem GlobalTheory.GeoActCompare.TameConj.mem_idealHat_of_idS {I : Ideal (𝓞 D.host.E)} {s : LatticeBasisLifts.OAf D} (hs : s ∈ Formalism.L2.DIV.idS D.host.F I) :
    ∀ z : Af D.host.F ⊗[D.host.F] D.host.E, swapAE D z = (s : EAf D) → z ∈ idealHat D I := by sorry
