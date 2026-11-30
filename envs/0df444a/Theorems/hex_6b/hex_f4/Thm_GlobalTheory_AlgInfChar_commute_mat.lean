-- Prove2me | Theorems.hex_6b.hex_f4.Thm_GlobalTheory_AlgInfChar_commute_mat
-- name    : GlobalTheory.AlgInfChar.commute_mat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:06:53.557134+00:00
-- url     : https://prove2.me/theorems/6bf4afb9-8dd0-5bed-99c7-7f22a9f37ba9
-- title:
--   Alg Inf Char: commute mat
-- statement:
--   The Alg Inf Char construction uses the commute mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L199-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L199-L248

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

theorem GlobalTheory.AlgInfChar.commute_mat (Ξ : AlgRep E a) (Z : Matrix (Fin Ξ.d) (Fin Ξ.d) ℂ) (hZ : ∀ X, Z * Ξ.dmat X = Ξ.dmat X * Z)
    (y : GL (Fin a) (Cinf E)) : Z * Ξ.mat y = Ξ.mat y * Z := by sorry
