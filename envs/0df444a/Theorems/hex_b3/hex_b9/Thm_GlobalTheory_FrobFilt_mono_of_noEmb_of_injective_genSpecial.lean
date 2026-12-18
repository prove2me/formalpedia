-- Prove2me | Theorems.hex_b3.hex_b9.Thm_GlobalTheory_FrobFilt_mono_of_noEmb_of_injective_genSpecial
-- name    : GlobalTheory.FrobFilt.mono_of_noEmb_of_injective_genSpecial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:49:44.214184+00:00
-- url     : https://prove2.me/theorems/b3b9f01a-9720-5a32-9ac6-253a6186c59e
-- title:
--   Frob Filt: mono of no Emb of injective gen Special
-- statement:
--   The Frob Filt construction uses the mono of no Emb of injective gen Special property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoOfNoEmbOfInjectiveGenSpecial.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoOfNoEmbOfInjectiveGenSpecial.lean#L17-L33

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_5e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfHomPull
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_1d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoOfNoEmbOfInjectiveGenSpecial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobFilt
open GlobalTheory GlobalTheory.FrobFilt

theorem GlobalTheory.FrobFilt.mono_of_noEmb_of_injective_genSpecial : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B : GlobalTheory.Vert.Model O) (A C : B.X.Modules) (φ : A ⟶ C), NoEmb B A → (∀ η : B.X, IsGenSpecial B η → Function.Injective (GlobalTheory.QCoh.stalkLinear φ η)) → Mono φ := by sorry
