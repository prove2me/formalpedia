-- Prove2me | Theorems.hex_b1.hex_7a.Thm_P2M_Formalism_L2_SG_Pf_Act_mem_dual__c1883f828dec
-- name    : P2M_Formalism_L2_SG_Pf_Act_mem_dual__c1883f828dec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:14.910257+00:00
-- url     : https://prove2.me/theorems/b17ad9de-9dd8-5fb7-945d-13270a561fb4
-- title:
--   P2 M Formalism L2 SG Pf Act mem dual  c1883f828dec: P2 M Formalism L2 SG Pf Act mem dual  c1883f828dec
-- statement:
--   The P2 M Formalism L2 SG Pf Act mem dual  c1883f828dec construction uses the P2 M Formalism L2 SG Pf Act mem dual  c1883f828dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LatSpanLeSpan.lean#L249-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LatSpanLeSpan.lean#L249-L252

import Mathlib
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {e f : Fin r → S.V}

theorem P2M_Formalism_L2_SG_Pf_Act_mem_dual__c1883f828dec {L : Submodule (𝓞 E) S.V} {x : S.V} :
    x ∈ Formalism.HermitianLatticesTheory.dual S.hT L ↔ ∀ m ∈ L, ∃ c : 𝓞 E, (c : E) = S.hT m x := by sorry

alias «Formalism».«L2».«SG».«Pf».«Act».«mem_dual'» := P2M_Formalism_L2_SG_Pf_Act_mem_dual__c1883f828dec
