-- Prove2me | Theorems.hex_89.hex_c8.Thm_P2M_GlobalTheory_ThK_TMapGood_I__lc_0ae9557296da
-- name    : P2M_GlobalTheory_ThK_TMapGood_I__lc_0ae9557296da
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T05:43:29.013876+00:00
-- url     : https://prove2.me/theorems/89c837fb-3169-5285-bfd3-a4229d361443
-- title:
--   P2 M Global Theory Th K TMap Good I  lc 0ae9557296da: P2 M Global Theory Th K TMap Good I  lc 0ae9557296da
-- statement:
--   The P2 M Global Theory Th K TMap Good I  lc 0ae9557296da construction uses the P2 M Global Theory Th K TMap Good I  lc 0ae9557296da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPolDataAlmostAllPlaces.lean#L187-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPolDataAlmostAllPlaces.lean#L187-L204

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_55.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchLinearCombination
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferencesSpanIntertwiners
import Definitions.hex_c0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsLocalIdentity
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelCoinvariantStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_05.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorizationStatement
import Definitions.hex_3c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleInnerUnitaryCompatibleStatement
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLocalGlobalStatement
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPolDataAlmostAllPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.TMapGood
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}

theorem P2M_GlobalTheory_ThK_TMapGood_I__lc_0ae9557296da (hK : KP) (hM : IsMatched B G X om om' R Rf) {ι : Type} (Ψ : ι → (Fin a' × Fin (a + a') → AF F) → ℂ)
    (hΨ : ∀ i, Ψ i ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) (z : ι →₀ ℂ) :
    G.M'.I om' (Finsupp.linearCombination ℂ Ψ z) = Finsupp.linearCombination ℂ (fun i => G.M'.I om' (Ψ i)) z := by sorry

alias «GlobalTheory».«ThK».«TMapGood».«I'_lc» := P2M_GlobalTheory_ThK_TMapGood_I__lc_0ae9557296da
