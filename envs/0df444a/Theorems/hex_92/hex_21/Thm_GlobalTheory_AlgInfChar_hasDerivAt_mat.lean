-- Prove2me | Theorems.hex_92.hex_21.Thm_GlobalTheory_AlgInfChar_hasDerivAt_mat
-- name    : GlobalTheory.AlgInfChar.hasDerivAt_mat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:05:52.349706+00:00
-- url     : https://prove2.me/theorems/92218f4f-8422-5c8b-aec4-c071e235732f
-- title:
--   Alg Inf Char: has Deriv At mat
-- statement:
--   The Alg Inf Char construction uses the has Deriv At mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L135-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L135-L138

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

theorem GlobalTheory.AlgInfChar.hasDerivAt_mat (Ξ : AlgRep E a) (c : ℝ → GL (Fin a) (Cinf E)) (X : Lie E a) (h0 : c 0 = 1)
    (hc : HasDerivAt (fun t => toL (c t).val) X 0) : HasDerivAt (fun t => Ξ.mat (c t)) (Ξ.dmat X) 0 := by sorry
