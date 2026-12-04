-- Prove2me | Theorems.hex_bb.hex_fa.Thm_Formalism_L2_SG_Pf_Act_rep_exists
-- name    : Formalism.L2.SG.Pf.Act.rep_exists
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:16:36.651425+00:00
-- url     : https://prove2.me/theorems/bbfa8cbc-5784-50d7-82b7-ae0443d2031a
-- title:
--   Act: rep exists
-- statement:
--   The Act construction uses the rep exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RatIota.lean#L168-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RatIota.lean#L168-L293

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

theorem Formalism.L2.SG.Pf.Act.rep_exists {F : LFlag S r T} {F' : LFlag S r T'} (hg0 : ((g : ℕ) : E) ≠ 0) {f : Fin r → S.V}
    {L : Submodule (𝓞 E) S.V} (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
    (hff : ∀ a b, S.hT (f a) (f b) = 0) (hef : ∀ a b, S.hT (F.fl.e a) (f b) = if a = b then 1 else 0)
    (hLp : ∀ x ∈ L, ∀ a, S.hT (F.fl.e a) x = 0 ∧ S.hT (f a) x = 0)
    (hΛ : Λ = latSpan aa F.fl.e ⊔ L ⊔ latSpan (fun a => (aa a)⁻¹) f) (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
    (hC : XLam Λ F ≤ Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F') :
    ∀ x' ∈ Lrep Λ F', ∃ x ∈ Lrep Λ F, x' - x ∈ Ideal.span {(g : 𝓞 E)} • Λ := by sorry
