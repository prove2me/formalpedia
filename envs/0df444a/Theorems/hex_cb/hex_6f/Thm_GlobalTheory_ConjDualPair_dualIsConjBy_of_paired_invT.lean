-- Prove2me | Theorems.hex_cb.hex_6f.Thm_GlobalTheory_ConjDualPair_dualIsConjBy_of_paired_invT
-- name    : GlobalTheory.ConjDualPair.dualIsConjBy_of_paired_invT
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:38:31.038215+00:00
-- url     : https://prove2.me/theorems/cb6ff57a-e1dd-5c88-8b29-714e0fd7c8de
-- title:
--   Conj Dual Pair: dual Is Conj By of paired inv T
-- statement:
--   The Conj Dual Pair construction uses the dual Is Conj By of paired inv T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CuspContragredientIsCMConjTwistOfPairedInvTransp.lean#L65-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CuspContragredientIsCMConjTwistOfPairedInvTransp.lean#L65-L100

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_9b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspContragredientIsCMConjTwistOfPairedInvTransp
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.ConjDualPair
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}

theorem GlobalTheory.ConjDualPair.dualIsConjBy_of_paired_invT : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (a : ℕ) (π : CuspSub L a)
    (ψ : HChar L), Paired (π.twist ψ⁻¹) (π.twist ψ⁻¹) invTOp → GlobalTheory.GalOfCusp.IsConjDualBy π ψ → DualIsConjBy π ψ := by sorry
