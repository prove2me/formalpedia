-- Prove2me | Theorems.hex_cc.hex_ad.Thm_GlobalTheory_Published_DepthZeroModel_data_exist
-- name    : GlobalTheory.Published.DepthZeroModel.data_exist
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:05:59.404745+00:00
-- url     : https://prove2.me/theorems/ccadd8f5-c3da-5173-a2b3-15c953645959
-- title:
--   Depth Zero Model: data exist
-- statement:
--   The Depth Zero Model construction uses the data exist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/TauOneCharacter.lean#L121-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/TauOneCharacter.lean#L121-L135

import Mathlib
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_11.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsEigenvalueGLOneEqCuspidalLabelGen_dec3bbb779c6c330
import Definitions.hex_13.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__TauOneCharacter_88bac91904664109
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DepthZeroModel
open GlobalTheory.SerSys.TameGen
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {g : ℕ} [Fact g.Prime]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.Published.DepthZeroModel.data_exist (p : Nat.Primes) : haveI : Fact p.1.Prime := ⟨p.2⟩
    ∃ (w : HeightOneSpectrum (𝓞 ℚ)) (A : ValuationSubring (AlgebraicClosure ℚ)) (_ : IsPlaceOver A w)
      (i : ℚ_[p.1] ≃+* w.adicCompletion ℚ), Continuous i ∧ ∀ (L : LabelDatum p.1) (θ : (ZMod p.1)ˣ →* ℂˣ),
      ∃ (σ : GlobalTheory.SmGL.IrrRep (GL (Fin 1) (w.adicCompletion ℚ))) (P : (ZMod p.1)[X]), (cls σ).IsCusp ∧
        IsCuspOf L P (tauOne θ).character ∧
        Inflates (σ.ρ.comp (Matrix.GeneralLinearGroup.map i.toRingHom)) (tauOne θ) := by sorry
