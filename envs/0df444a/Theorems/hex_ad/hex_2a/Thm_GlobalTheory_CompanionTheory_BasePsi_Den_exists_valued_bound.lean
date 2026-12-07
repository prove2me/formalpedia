-- Prove2me | Theorems.hex_ad.hex_2a.Thm_GlobalTheory_CompanionTheory_BasePsi_Den_exists_valued_bound
-- name    : GlobalTheory.CompanionTheory.BasePsi.Den.exists_valued_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:47:59.694901+00:00
-- url     : https://prove2.me/theorems/ad2a1f95-510a-5932-ada2-291c6d53e09a
-- title:
--   Den: exists valued bound
-- statement:
--   The Den construction uses the exists valued bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundedDenominatorsCompactIdeleSet.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundedDenominatorsCompactIdeleSet.lean#L19-L36

import Mathlib
import Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_6c.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedDenominatorsCompactIdeleSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1 GlobalTheory.CompanionTheory.BasePsi
open scoped ENNReal NNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasePsi GlobalTheory.CompanionTheory.BasePsi.Den
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.BasePsi.Den.exists_valued_bound (v : HeightOneSpectrum (𝓞 F)) {C : Set (Fv F v)} (hC : IsCompact C) :
    ∃ γ : WithZero (Multiplicative ℤ), γ ≠ 0 ∧ ∀ x ∈ C, Valued.v x ≤ γ := by sorry
