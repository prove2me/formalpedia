-- Prove2me | Theorems.hex_5d.hex_93.Thm_GlobalTheory_AlgInfChar_dualL_comm
-- name    : GlobalTheory.AlgInfChar.dualL_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:06:47.353254+00:00
-- url     : https://prove2.me/theorems/5d9325ac-1e38-58c0-92f3-86a49db13f79
-- title:
--   Alg Inf Char: dual L comm
-- statement:
--   The Alg Inf Char construction uses the dual L comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L447-L462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L447-L462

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

theorem GlobalTheory.AlgInfChar.dualL_comm (Ξ : AlgRep E a) (i j k l : Fin a) (x y : Cinf E) :
    dualL Ξ i j x * dualL Ξ k l y - dualL Ξ k l y * dualL Ξ i j x =
      (if j = k then dualL Ξ i l (x * y) else 0) - (if l = i then dualL Ξ k j (x * y) else 0) := by sorry
