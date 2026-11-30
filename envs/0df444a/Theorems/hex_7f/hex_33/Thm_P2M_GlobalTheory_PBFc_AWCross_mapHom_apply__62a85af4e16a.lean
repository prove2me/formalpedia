-- Prove2me | Theorems.hex_7f.hex_33.Thm_P2M_GlobalTheory_PBFc_AWCross_mapHom_apply__62a85af4e16a
-- name    : P2M_GlobalTheory_PBFc_AWCross_mapHom_apply__62a85af4e16a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:04:25.397786+00:00
-- url     : https://prove2.me/theorems/7f33fc0c-22aa-4849-ba36-3df9d66d1953
-- title:
--   P2 M Global Theory PBFc AWCross map Hom apply  62a85af4e16a: P2 M Global Theory PBFc AWCross map Hom apply  62a85af4e16a
-- statement:
--   The P2 M Global Theory PBFc AWCross map Hom apply  62a85af4e16a construction uses the P2 M Global Theory PBFc AWCross map Hom apply  62a85af4e16a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GagaLineGeneratorEmbedding.lean#L39-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GagaLineGeneratorEmbedding.lean#L39-L39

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

theorem P2M_GlobalTheory_PBFc_AWCross_mapHom_apply__62a85af4e16a (F G : Shv R) {U : Scheme.{0}} (y : Sec F U) (φ : F ⟶ G) : mapHom F G y φ = Sec.map φ y := by sorry

alias «GlobalTheory».«PBFc».«AWCross».«mapHom_apply'» := P2M_GlobalTheory_PBFc_AWCross_mapHom_apply__62a85af4e16a
