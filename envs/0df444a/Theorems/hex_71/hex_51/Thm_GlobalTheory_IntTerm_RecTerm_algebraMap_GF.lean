-- Prove2me | Theorems.hex_71.hex_51.Thm_GlobalTheory_IntTerm_RecTerm_algebraMap_GF
-- name    : GlobalTheory.IntTerm.RecTerm.algebraMap_GF
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:50:45.399787+00:00
-- url     : https://prove2.me/theorems/7151b318-f08a-5077-847d-f76da465748b
-- title:
--   Rec Term: algebra Map GF
-- statement:
--   The Rec Term construction uses the algebra Map GF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L518-L524
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GqPtOfNeZeroIff.lean#L518-L524

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u u' : D.what₂.Word}

theorem GlobalTheory.IntTerm.RecTerm.algebraMap_GF (t : RecTerm D u u') :
    algebraMap D.host.F D.host.E (t.GF D.host.F) =
      t.minor (D.R.rS + 1) le_rfl * star (t.minor (D.R.rS + 1) le_rfl) -
        ((D.mem u).A.T : D.host.E) * ((D.mem u').A.T : D.host.E) *
          (t.minor D.R.rS (Nat.le_succ _) * star (t.minor D.R.rS (Nat.le_succ _))) := by sorry
