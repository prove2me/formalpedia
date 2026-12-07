-- Prove2me | Theorems.hex_58.hex_fd.Thm_PositivityTheory_ThKCT_Ker_hT_vv
-- name    : PositivityTheory.ThKCT.Ker.hT_vv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:12:30.932224+00:00
-- url     : https://prove2.me/theorems/58fd5e43-b125-5c06-a105-2ef4cab18826
-- title:
--   Ker: h T vv
-- statement:
--   The Ker construction uses the h T vv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KerGeo.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KerGeo.lean#L21-L28

import Definitions.hex_58.hex_7f.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpAlg
import Definitions.hex_bc.hex_5d.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneAd
import Definitions.hex_c8.hex_22.Def_Development_WeilBound_ThetaLifts_SmallCones_KerGeo
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Ker
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.Mix
open GlobalTheory.Doubling (absE)
open Matrix (vecMulVec)
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {c : S →ₐ[R] S} {n d n₁ d₁ : ℕ}
  {J : Matrix (Fin n) (Fin n) S} {J' : Matrix (Fin d) (Fin d) S}

theorem PositivityTheory.ThKCT.Ker.hT_vv (a a' : Fin n → S) (b b' : Fin d → S) :
    hTens c J J' (vecMulVec a b) (vecMulVec a' b') = bf c.toRingHom J a a' * bf c.toRingHom J' b b' := by sorry
