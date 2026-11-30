-- Prove2me | Theorems.hex_56.hex_02.Thm_GlobalTheory_AlgInfChar_dmat_bracket
-- name    : GlobalTheory.AlgInfChar.dmat_bracket
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:05:26.093813+00:00
-- url     : https://prove2.me/theorems/560269f4-5402-5364-8947-dbea7cfb99d0
-- title:
--   Alg Inf Char: dmat bracket
-- statement:
--   The Alg Inf Char construction uses the dmat bracket property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L140-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L140-L166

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
open scoped Matrix.Norms.Operator

theorem GlobalTheory.AlgInfChar.dmat_bracket (Ξ : AlgRep E a) (X Y : Matrix (Fin a) (Fin a) (Cinf E)) :
    Ξ.dmat (toL X) * Ξ.dmat (toL Y) - Ξ.dmat (toL Y) * Ξ.dmat (toL X) = Ξ.dmat (toL (X * Y - Y * X)) := by sorry
