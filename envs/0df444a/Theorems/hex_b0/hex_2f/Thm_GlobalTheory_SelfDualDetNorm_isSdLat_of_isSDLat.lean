-- Prove2me | Theorems.hex_b0.hex_2f.Thm_GlobalTheory_SelfDualDetNorm_isSdLat_of_isSDLat
-- name    : GlobalTheory.SelfDualDetNorm.isSdLat_of_isSDLat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:51:07.040319+00:00
-- url     : https://prove2.me/theorems/b02f2080-3e6f-5c35-a2dc-b5ed7affa13d
-- title:
--   Self Dual Det Norm: is Sd Lat of is SDLat
-- statement:
--   The Self Dual Det Norm construction uses the is Sd Lat of is SDLat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelDetIdealSelfDualNormOne.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelDetIdealSelfDualNormOne.lean#L19-L27

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_3a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelDetIdealSelfDualNormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
open GlobalTheory GlobalTheory.SelfDualDetNorm

theorem GlobalTheory.SelfDualDetNorm.isSdLat_of_isSDLat {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
    (L : Submodule (𝓞 E) (Fin n → E)) (hL : IsSDLat E n L) : Formalism.L2.Col.IsSdLat (E := E) L := by sorry
