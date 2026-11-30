-- Prove2me | Theorems.hex_90.hex_21.Thm_Formalism_L2_NC_Read_frob_eq
-- name    : Formalism.L2.NC.Read.frob_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:49:59.567057+00:00
-- url     : https://prove2.me/theorems/902178d1-9242-5724-bcac-e6238a62e88b
-- title:
--   Read: frob eq
-- statement:
--   The Read construction uses the frob eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ChiDefs.lean#L142-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ChiDefs.lean#L142-L156

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]

theorem Formalism.L2.NC.Read.frob_eq {A K L : Type} [CommRing A] [CommRing K] [CommRing L]
    {pl : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω} {φ φ' : G E Ω →* Aˣ} {rd : A →+* K} {eL : L →+* K}
    {embC : L →+* ℂ} {χ : HC E} {w : ℤ} (h : Read pl φ rd eL embC χ w) (h' : Read pl φ' rd eL embC χ w)
    (hC : Function.Injective embC) :
    ∃ B : Finset (HeightOneSpectrum (𝓞 E)), ∀ P ∉ B, ∀ σ : G E Ω, IsFrob (F := E) (pl P) (normV P) σ →
      rd (φ σ : A) = rd (φ' σ : A) := by sorry
