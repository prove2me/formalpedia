-- Prove2me | Theorems.hex_54.hex_3a.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_wtLog_eq_d77b9074d32e
-- name    : P2M_Formalism_BasicNotions_Examples__PlOver_wtLog_eq_d77b9074d32e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:56:37.483949+00:00
-- url     : https://prove2.me/theorems/543a4b00-86a8-5c84-ae19-9de3601b930c
-- title:
--   P2 M Formalism Basic Notions Examples  Pl Over wt Log eq d77b9074d32e: P2 M Formalism Basic Notions Examples  Pl Over wt Log eq d77b9074d32e
-- statement:
--   The P2 M Formalism Basic Notions Examples  Pl Over wt Log eq d77b9074d32e construction uses the P2 M Formalism Basic Notions Examples  Pl Over wt Log eq d77b9074d32e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlLBridge.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlLBridge.lean#L20-L35

import Definitions.hex_4b.hex_58.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlOver
import Definitions.hex_d8.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlLBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.PlOver
open NumberField IsDedekindDomain
variable (D : D7)

theorem P2M_Formalism_BasicNotions_Examples__PlOver_wtLog_eq_d77b9074d32e (p : ℕ) [hp : Fact p.Prime]
    (v : {v : HeightOneSpectrum (𝓞 D.what₂.LL) // ((p : ℕ) : 𝓞 D.what₂.LL) ∈ v.asIdeal}) :
    (eWL D.what₂.LL v.1 : ℝ) * Real.log (Ideal.absNorm v.1.asIdeal : ℝ) /
        (Real.log (p : ℝ) * (Module.finrank ℚ D.what₂.LL : ℝ)) =
      (D.what₂.places.ramIdx (plLEquiv D p v).1 : ℝ) *
        (padicValNat p (Ideal.absNorm (D.plEq (plLEquiv D p v).1).asIdeal) : ℝ) /
        (Module.finrank ℚ D.what₂.LL : ℝ) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«PlOver».«wtLog_eq» := P2M_Formalism_BasicNotions_Examples__PlOver_wtLog_eq_d77b9074d32e
