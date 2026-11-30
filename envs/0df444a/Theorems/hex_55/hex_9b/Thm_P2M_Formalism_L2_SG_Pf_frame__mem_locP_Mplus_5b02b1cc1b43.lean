-- Prove2me | Theorems.hex_55.hex_9b.Thm_P2M_Formalism_L2_SG_Pf_frame__mem_locP_Mplus_5b02b1cc1b43
-- name    : P2M_Formalism_L2_SG_Pf_frame__mem_locP_Mplus_5b02b1cc1b43
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:58:13.946611+00:00
-- url     : https://prove2.me/theorems/559b14e3-9cbe-50de-ae2e-031e378aabbe
-- title:
--   P2 M Formalism L2 SG Pf frame  mem loc P Mplus 5b02b1cc1b43: P2 M Formalism L2 SG Pf frame  mem loc P Mplus 5b02b1cc1b43
-- statement:
--   The P2 M Formalism L2 SG Pf frame  mem loc P Mplus 5b02b1cc1b43 construction uses the P2 M Formalism L2 SG Pf frame  mem loc P Mplus 5b02b1cc1b43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L1311-L1338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L1311-L1338

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable {g : ℕ} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} {F' : LFlag S r T'}

theorem P2M_Formalism_L2_SG_Pf_frame__mem_locP_Mplus_5b02b1cc1b43 (hL : IsLift Λ F) (hF : IsFixedConv Λ g F) (P : HeightOneSpectrum (𝓞 E))
    (hg : (g : 𝓞 E) ∈ P.asIdeal) (ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)) (hξ : AdmWit Λ g F F' ξ)
    (b : Fin (r + 1)) :
    frame F' b ∈ (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Mplus Λ g F F' ξ)) := by sorry

alias «Formalism».«L2».«SG».«Pf».«frame'_mem_locP_Mplus» := P2M_Formalism_L2_SG_Pf_frame__mem_locP_Mplus_5b02b1cc1b43
