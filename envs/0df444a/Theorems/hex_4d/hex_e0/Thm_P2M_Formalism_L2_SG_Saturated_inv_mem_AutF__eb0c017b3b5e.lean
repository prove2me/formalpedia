-- Prove2me | Theorems.hex_4d.hex_e0.Thm_P2M_Formalism_L2_SG_Saturated_inv_mem_AutF__eb0c017b3b5e
-- name    : P2M_Formalism_L2_SG_Saturated_inv_mem_AutF__eb0c017b3b5e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:28:41.984645+00:00
-- url     : https://prove2.me/theorems/4de05d80-253a-4ebd-aa5b-e414382b77a7
-- title:
--   P2 M Formalism L2 SG Saturated inv mem Aut F  eb0c017b3b5e: P2 M Formalism L2 SG Saturated inv mem Aut F  eb0c017b3b5e
-- statement:
--   The P2 M Formalism L2 SG Saturated inv mem Aut F  eb0c017b3b5e construction uses the P2 M Formalism L2 SG Saturated inv mem Aut F  eb0c017b3b5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L127-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L127-L140

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T}

theorem P2M_Formalism_L2_SG_Saturated_inv_mem_AutF__eb0c017b3b5e {β : S.V ≃ₗ[E] S.V} (h : β ∈ AutF Λ F) : β⁻¹ ∈ AutF Λ F := by sorry

alias «Formalism».«L2».«SG».«Saturated».«inv_mem_AutF'» := P2M_Formalism_L2_SG_Saturated_inv_mem_AutF__eb0c017b3b5e
