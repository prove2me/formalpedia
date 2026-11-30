-- Prove2me | Theorems.hex_ac.hex_e3.Thm_GlobalTheory_AlgInfChar_dualLieActionMatrixUnit_commutator_formula
-- name    : GlobalTheory.AlgInfChar.dualLieActionMatrixUnit_commutator_formula
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:05:27.597576+00:00
-- url     : https://prove2.me/theorems/ace3eeb3-84b8-5eb3-88f4-835d4f6eb136
-- title:
--   Alg Inf Char: dual Lie Action Matrix Unit commutator formula
-- statement:
--   The Alg Inf Char construction uses the dual Lie Action Matrix Unit commutator formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L464-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L464-L478

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Topology GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL
open GlobalTheory GlobalTheory.AlgInfChar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.AlgInfChar.dualLieActionMatrixUnit_commutator_formula (Ξ : AlgRep E a) (τ τ' : E →+* ℂ) (i j k l : Fin a) :
    dualE Ξ τ i j * dualE Ξ τ' k l - dualE Ξ τ' k l * dualE Ξ τ i j =
      (if j = k then (1 / 4 : ℂ) • (dualL Ξ i l (atEmb τ 1 * atEmb τ' 1) - dualL Ξ i l (atEmb τ .I * atEmb τ' .I) -
        Complex.I • (dualL Ξ i l (atEmb τ 1 * atEmb τ' .I) + dualL Ξ i l (atEmb τ .I * atEmb τ' 1))) else 0) -
      (if l = i then (1 / 4 : ℂ) • (dualL Ξ k j (atEmb τ 1 * atEmb τ' 1) - dualL Ξ k j (atEmb τ .I * atEmb τ' .I) -
        Complex.I • (dualL Ξ k j (atEmb τ 1 * atEmb τ' .I) + dualL Ξ k j (atEmb τ .I * atEmb τ' 1))) else 0) := by sorry
