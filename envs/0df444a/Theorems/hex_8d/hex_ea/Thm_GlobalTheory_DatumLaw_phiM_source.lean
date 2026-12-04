-- Prove2me | Theorems.hex_8d.hex_ea.Thm_GlobalTheory_DatumLaw_phiM_source
-- name    : GlobalTheory.DatumLaw.phiM_source
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:45:04.078025+00:00
-- url     : https://prove2.me/theorems/8dea0a53-a393-5c90-b271-4de819645a29
-- title:
--   Datum Law: phi M source
-- statement:
--   The Datum Law construction uses the phi M source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L692-L714
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L692-L714

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
  {k₀ k₁ rS r t i c' n' c n : ℕ}

theorem GlobalTheory.DatumLaw.phiM_source (hk : k₀ ≤ n') (hr : k₁ + rS ≤ r) (ha : n' + c' = r + i * t) (hb : r + i * t ≤ n + c)
    (J : Subgroup (Sp E (n' + c') ≃ₗ[E] Sp E (n' + c'))) (hJ : J ≤ stabL E _ (lamY P (qOf P) n' c' fun i => i + 1))
    (hL : ∀ g ∈ J, LevG P k₁ rS r t (n' + c') (entB (qOf P) k₀ c' n' c' n' (fun i => i + 1) (fun i => i + 1) g.toLinearMap))
    {g : Sp E (n' + c') ≃ₗ[E] Sp E (n' + c')} (hg : g ∈ J) (x : HomE E (n' + c') (n + c)) :
    PhiM ψ χ k₀ k₁ rS r t i c' n' c n (x ∘ₗ g.toLinearMap) * unitV (χ i) ((LinearEquiv.det g : Eˣ) : E) =
      lamGvS ψ χ k₁ r t i (entB (qOf P) k₀ c' n' c' n' (fun i => i + 1) (fun i => i + 1) g.toLinearMap) *
        PhiM ψ χ k₀ k₁ rS r t i c' n' c n x := by sorry
