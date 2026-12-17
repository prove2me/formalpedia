-- Prove2me | Theorems.hex_81.hex_3e.Thm_GlobalTheory_Mem_R3_LinkLev_spack_X_eq_of_heq
-- name    : GlobalTheory.Mem.R3.LinkLev.spack_X_eq_of_heq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:36:17.269628+00:00
-- url     : https://prove2.me/theorems/813ebba5-7f31-57c0-a6c9-2fb81b235144
-- title:
--   Link Lev: spack X eq of heq
-- statement:
--   The Link Lev construction uses the spack X eq of heq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLevelConjugateCharacter.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLevelConjugateCharacter.lean#L15-L18

import Mathlib
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapBaseTiedSel
import Definitions.hex_79.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IsLinked
import Definitions.hex_4c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealPins3RealTOf
import Definitions.hex_9c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealPinsRealTOf
import Definitions.hex_28.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeqIotaIffEqTransCastAdelicGroup
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToSTiesRPin
import Definitions.hex_94.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLevelConjugateCharacter
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.Lev
open GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LinkLev

theorem GlobalTheory.Mem.R3.LinkLev.spack_X_eq_of_heq {D : D7} {F F' : ∀ u, Formalism.L2.Forms.Forms0 D u} (hF : F = F') (P : GlobalTheory.Mem.SRe.SPack D F)
    (P' : GlobalTheory.Mem.SRe.SPack D F') (h : HEq P P') : P.X = P'.X := by sorry
