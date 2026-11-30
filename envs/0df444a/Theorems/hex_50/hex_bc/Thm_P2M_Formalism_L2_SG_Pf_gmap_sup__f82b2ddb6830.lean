-- Prove2me | Theorems.hex_50.hex_bc.Thm_P2M_Formalism_L2_SG_Pf_gmap_sup__f82b2ddb6830
-- name    : P2M_Formalism_L2_SG_Pf_gmap_sup__f82b2ddb6830
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:58:37.735343+00:00
-- url     : https://prove2.me/theorems/50bc5fbf-0a62-45cc-83a5-b943e2c29f9a
-- title:
--   P2 M Formalism L2 SG Pf gmap sup  f82b2ddb6830: P2 M Formalism L2 SG Pf gmap sup  f82b2ddb6830
-- statement:
--   The P2 M Formalism L2 SG Pf gmap sup  f82b2ddb6830 construction uses the P2 M Formalism L2 SG Pf gmap sup  f82b2ddb6830 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L42-L43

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (β : S.V ≃ₗ[E] S.V)

theorem P2M_Formalism_L2_SG_Pf_gmap_sup__f82b2ddb6830 (A B : Submodule (𝓞 E) S.V) :
    Formalism.HermitianLatticesTheory.gmap β (A ⊔ B) = Formalism.HermitianLatticesTheory.gmap β A ⊔ Formalism.HermitianLatticesTheory.gmap β B := by sorry

alias «Formalism».«L2».«SG».«Pf».«gmap_sup'» := P2M_Formalism_L2_SG_Pf_gmap_sup__f82b2ddb6830
