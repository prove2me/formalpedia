-- Prove2me | Theorems.hex_7c.hex_0d.Thm_Formalism_L2_SG_Pf_Act_iotaCompat_iff
-- name    : Formalism.L2.SG.Pf.Act.iotaCompat_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:16:30.080129+00:00
-- url     : https://prove2.me/theorems/7c0dd31d-1afe-5d22-a283-7e4bbe151aa6
-- title:
--   Act: iota Compat iff
-- statement:
--   The Act construction uses the iota Compat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RatIota.lean#L307-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RatIota.lean#L307-L353

import Mathlib
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_71.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActFrame
import Definitions.hex_a2.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaDictPf
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  (Λ : Submodule (𝓞 E) S.V) (g : ℕ)

theorem Formalism.L2.SG.Pf.Act.iotaCompat_iff {F : LFlag S r T} {F1 F2 : LFlag S r T'} (β : S.V ≃ₗ[E] S.V)
    (hβΛ : Formalism.HermitianLatticesTheory.gmap β Λ = Λ)
    (hN1 : XLam Λ F1 ≤ Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F)
    (hN1' : XLam Λ F ≤ Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F1)
    (hN2 : XLam Λ F2 ≤ Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F)
    (hβX : ∀ x ∈ XLam Λ F1, β x ∈ XLam Λ F2)
    (hrep : ∀ x' ∈ Lrep Λ F1, ∃ x ∈ Lrep Λ F, x' - x ∈ Ideal.span {(g : 𝓞 E)} • Λ)
    (hrep' : ∀ x ∈ Lrep Λ F, ∃ x' ∈ Lrep Λ F1, x - x' ∈ Ideal.span {(g : 𝓞 E)} • Λ) :
    IotaCompat Λ F F1 F2 β g ↔ ∀ x ∈ Lrep Λ F, β x - x ∈ NgX Λ g F F := by sorry
