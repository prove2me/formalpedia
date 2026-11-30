-- Prove2me | Theorems.hex_b6.hex_06.Thm_P2M_GlobalTheory_PBFc_AWCross_map_comp_apply__73462a09b69b
-- name    : P2M_GlobalTheory_PBFc_AWCross_map_comp_apply__73462a09b69b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:06:21.792799+00:00
-- url     : https://prove2.me/theorems/b60624a3-f36f-43b6-80f9-28ec36784384
-- title:
--   P2 M Global Theory PBFc AWCross map comp apply  73462a09b69b: P2 M Global Theory PBFc AWCross map comp apply  73462a09b69b
-- statement:
--   The P2 M Global Theory PBFc AWCross map comp apply  73462a09b69b construction uses the P2 M Global Theory PBFc AWCross map comp apply  73462a09b69b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GagaLineGeneratorEmbedding.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GagaLineGeneratorEmbedding.lean#L36-L37

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_5d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GagaLineGeneratorEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
noncomputable section
open GlobalTheory GlobalTheory.PBFc GlobalTheory.PBFc.AWCross
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_PBFc_AWCross_map_comp_apply__73462a09b69b {F G H : Shv R} (f : F ⟶ G) (g : G ⟶ H) {U : Scheme.{0}} (y : Sec F U) :
    Sec.map (f ≫ g) y = Sec.map g (Sec.map f y) := by sorry

alias «GlobalTheory».«PBFc».«AWCross».«map_comp_apply'» := P2M_GlobalTheory_PBFc_AWCross_map_comp_apply__73462a09b69b
