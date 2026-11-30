-- Prove2me | Theorems.hex_89.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Model_res_spread_24b90255a68c
-- name    : P2M_GroundTheory_Heights__Heights_Model_res_spread_24b90255a68c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:58.716221+00:00
-- url     : https://prove2.me/theorems/8946531b-d784-523c-a439-dce1e21de39b
-- title:
--   P2 M Ground Theory Heights  Heights Model res spread 24b90255a68c: P2 M Ground Theory Heights  Heights Model res spread 24b90255a68c
-- statement:
--   The P2 M Ground Theory Heights  Heights Model res spread 24b90255a68c construction uses the P2 M Ground Theory Heights  Heights Model res spread 24b90255a68c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadGlue.lean#L57-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadGlue.lean#L57-L79

import Mathlib
import Definitions.hex_e0.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadGlue
import Definitions.hex_25.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsIsoGlueTwo
import Definitions.hex_04.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PVectorBundleLocal
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle
import Definitions.hex_b9.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueCoherence
import Definitions.hex_bf.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Model_res_spread_24b90255a68c {T' T V W Q Y : Scheme.{0}} (u : T' ⟶ T) {g : T ⟶ V} {ℓ : V ⟶ W} {t : T ⟶ Q}
    {gW : Q ⟶ W} {ιQ : Q ⟶ Y} {ι : T ⟶ Y} (mRh : g ≫ ℓ = t ≫ gW) (hιQ : t ≫ ιQ = ι)
    {g' : T' ⟶ V} {s : T' ⟶ Q} {ι' : T' ⟶ Y} (eg : u ≫ g = g') (es : u ≫ t = s) (eι : u ≫ ι = ι')
    (A : g' ≫ ℓ = s ≫ gW) (B : s ≫ ιQ = ι') {E' : W.Modules} {E : Y.Modules}
    (α : (Scheme.Modules.pullback gW).obj E' ≅ (Scheme.Modules.pullback ιQ).obj E) :
    pullbackCompIso eg (Iso.refl ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback ℓ).obj E'))) ≪≫
      (Scheme.Modules.pullback u).mapIso ((pullbackCompIso mRh (Iso.refl _)).symm ≪≫
        pullbackCompIso (rfl : t ≫ gW = t ≫ gW) α ≪≫ (pullbackCompIso hιQ (Iso.refl _)).symm) ≪≫
      (pullbackCompIso eι (Iso.refl ((Scheme.Modules.pullback ι).obj E))).symm =
    (pullbackCompIso A (Iso.refl _)).symm ≪≫ pullbackCompIso (rfl : s ≫ gW = s ≫ gW) α ≪≫
      (pullbackCompIso B (Iso.refl _)).symm := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«res_spread» := P2M_GroundTheory_Heights__Heights_Model_res_spread_24b90255a68c
