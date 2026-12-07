-- Prove2me | Theorems.hex_88.hex_14.Thm_Ad3_K_GA_CtvP_shiftU_alt_alt
-- name    : Ad3.K.GA.CtvP.shiftU_alt_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:28.399594+00:00
-- url     : https://prove2.me/theorems/88144a54-ff44-5f0a-b315-49f1371166ac
-- title:
--   Ctv P: shift U alt alt
-- statement:
--   The Ctv P construction uses the shift U alt alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/InverseLowerLeftNeZero.lean#L214-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/InverseLowerLeftNeZero.lean#L214-L221

import Definitions.hex_05.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_HeisenbergLowerCommuteMiddle
import Definitions.hex_e3.hex_d5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_InverseLowerLeftNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing Classical
open Ad3 Ad3.K Ad3.K.GA Ad3.K.GA.CtvP
variable {K : Type} [Field K] [NumberField K]
open Ad3.K.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap K 𝔸[K]
variable {V : Submodule ℂ (G3K K → ℂ)} (hV : WhAK V) {W : G3K K → ℂ} (hW : W ∈ V) (g : G3K K)
  (ξ : Fin 2 → K) (γ : GL (Fin 2) K)
include hV hW

theorem Ad3.K.GA.CtvP.shiftU_alt_alt (y : Fin 3 → 𝔸[K]) (s : 𝔸[K]) :
    fU W g ξ γ (y + Pi.single 2 s) = (adelicChar K (𝔞 (γ.val 1 1) * s) : ℂ) * fU W g ξ γ y := by sorry
