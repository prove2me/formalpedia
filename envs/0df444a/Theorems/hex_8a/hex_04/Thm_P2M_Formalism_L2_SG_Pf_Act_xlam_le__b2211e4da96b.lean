-- Prove2me | Theorems.hex_8a.hex_04.Thm_P2M_Formalism_L2_SG_Pf_Act_xlam_le__b2211e4da96b
-- name    : P2M_Formalism_L2_SG_Pf_Act_xlam_le__b2211e4da96b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:18:40.908236+00:00
-- url     : https://prove2.me/theorems/8a04057a-a4c6-5bd1-b187-dfab1561f79b
-- title:
--   P2 M Formalism L2 SG Pf Act xlam le  b2211e4da96b: P2 M Formalism L2 SG Pf Act xlam le  b2211e4da96b
-- statement:
--   The P2 M Formalism L2 SG Pf Act xlam le  b2211e4da96b construction uses the P2 M Formalism L2 SG Pf Act xlam le  b2211e4da96b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RatIota.lean#L108-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RatIota.lean#L108-L166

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

theorem P2M_Formalism_L2_SG_Pf_Act_xlam_le__b2211e4da96b {F : LFlag S r T} {F' : LFlag S r T'} (hAdm : IsAdmissible Λ g F F') (hF : IsFixedConv Λ g F)
    (hF' : IsFixedConv Λ g F') : XLam Λ F ≤ Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F' := by sorry

alias «Formalism».«L2».«SG».«Pf».«Act».«xlam_le'» := P2M_Formalism_L2_SG_Pf_Act_xlam_le__b2211e4da96b
