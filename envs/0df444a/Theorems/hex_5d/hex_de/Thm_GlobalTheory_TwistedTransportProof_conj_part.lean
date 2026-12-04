-- Prove2me | Theorems.hex_5d.hex_de.Thm_GlobalTheory_TwistedTransportProof_conj_part
-- name    : GlobalTheory.TwistedTransportProof.conj_part
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:07:14.34721+00:00
-- url     : https://prove2.me/theorems/5dde94cc-f55c-5c9e-9756-078906a8db2f
-- title:
--   Twisted Transport Proof: conj part
-- statement:
--   The Twisted Transport Proof construction uses the conj part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedTransportOfLatClaims.lean#L127-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedTransportOfLatClaims.lean#L127-L183

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_a8.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransportPrinc
import Definitions.hex_cb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatioConjOfToricRatioConjugates
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomothetyLatSum
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassInvOfUnitTrivial
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValCoordOfMemHatOUnits
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_49.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedTransportOfLatClaims
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
open GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols (IsTwistedSum IsSymbol conjChar classOf)
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (IsConjWt IsConjChar upIdele IsLatOf)
open GlobalTheory.ToricTransport (coordIn IsDatum TwistedTransport)
open GlobalTheory GlobalTheory.TwistedTransportProof

theorem GlobalTheory.TwistedTransportProof.conj_part {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K} {ι : K →+* ℂ} (h2 : Module.finrank ℚ K = 2)
    (hd : 0 < d) (hδ : δ ^ 2 = -(d : K)) {g : ℂ ≃+* ℂ} {t : (Af K)ˣ} {Λ₀ Λ₁ : PeriodPair} {Ω₀ Ω₁ : ℂ}
    (hΩ₀ : Ω₀ ^ 12 = latDisc Λ₀) (hTT : TorsTransport ι g t Λ₀ Λ₁ Ω₀ Ω₁) (hC : LatConj)
    (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra K E] (I : Type) [Fintype I] (φ : I → E →+* ℂ) (s : ℕ)
    (κ : I → ℕ) (𝔣 : Ideal (OF E)) (Q : Finset (HeightOneSpectrum (OF E))) (χ : HChar E) (hD : IsDatum ι φ s κ 𝔣 Q χ)
    (κ' : I → ℕ) (χ' : HChar E) (hw : IsConjWt φ g κ κ') (hcc : IsConjChar φ s κ' g χ χ')
    (ψ : PicO (condQ 𝔣 Q) →* ℂˣ) (T T' : ℂ) (hT : IsTwistedSum φ s κ (condQ 𝔣 Q) χ ψ T)
    (hT' : IsTwistedSum φ s κ' (condQ 𝔣 Q) χ' (conjChar g ψ) T') :
    g (coordIn E d s κ Ω₀ T) =
      coordIn E d s κ Ω₁ ((((modF t : ℝ) : ℂ) ^ (∑ i, κ i))⁻¹ *
        (GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport.lamF s χ' (upIdele K E t) * ((conjChar g ψ (classOf K (condQ 𝔣 Q) t) : ℂˣ) : ℂ))⁻¹ * T') := by sorry
