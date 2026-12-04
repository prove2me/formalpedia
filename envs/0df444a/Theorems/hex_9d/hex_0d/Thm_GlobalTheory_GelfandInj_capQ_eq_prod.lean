-- Prove2me | Theorems.hex_9d.hex_0d.Thm_GlobalTheory_GelfandInj_capQ_eq_prod
-- name    : GlobalTheory.GelfandInj.capQ_eq_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:54:20.248827+00:00
-- url     : https://prove2.me/theorems/9d0dd766-4afb-5359-bfba-35007cffdcb1
-- title:
--   Gelfand Inj: cap Q eq prod
-- statement:
--   The Gelfand Inj construction uses the cap Q eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GelfandInvariantsDetermineMultiset.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GelfandInvariantsDetermineMultiset.lean#L13-L21

import Mathlib
import Definitions.hex_68.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Tpr
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_9f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CapelliOfGelfand
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_3e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GelfandInvariantsDetermineMultiset
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct
open GlobalTheory GlobalTheory.GelfandInj
open Finset Polynomial

theorem GlobalTheory.GelfandInj.capQ_eq_prod (m : ℕ) (χ : Fin (m+1) → ℂ) :
    GlobalTheory.CapelliNewton.capQ m χ
      = (((Multiset.map χ Finset.univ.val).map (fun a => ((m : ℂ) / 2 - a))).map (fun a => X - C a)).prod := by sorry
