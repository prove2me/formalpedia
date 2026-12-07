-- Prove2me | Theorems.hex_98.hex_0b.Thm_GlobalTheory_CompanionTheory_AdeleDual_exists_eq_adelicChar_mul
-- name    : GlobalTheory.CompanionTheory.AdeleDual.exists_eq_adelicChar_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:57:47.588536+00:00
-- url     : https://prove2.me/theorems/980bb854-854d-5397-aacc-0462d23725da
-- title:
--   Adele Dual: exists eq adelic Char mul
-- statement:
--   The Adele Dual construction uses the exists eq adelic Char mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/ExistsEqAdelicCharMul.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/ExistsEqAdelicCharMul.lean#L12-L22

import Mathlib
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_3e.hex_96.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsEqAdelicCharMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdeleDual
open GroundTheory.Global
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.AdeleDual.exists_eq_adelicChar_mul (χ : AddChar (AdeleRing (𝓞 F) F) ℂ) (hc : Continuous χ)
    (hF : ∀ a : F, χ (algebraMap F (AdeleRing (𝓞 F) F) a) = 1) :
    ∃ ξ : F, ∀ x, χ x = (adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * x) : ℂ) := by sorry
