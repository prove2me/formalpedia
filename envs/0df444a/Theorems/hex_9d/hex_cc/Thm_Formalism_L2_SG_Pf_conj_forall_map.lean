-- Prove2me | Theorems.hex_9d.hex_cc.Thm_Formalism_L2_SG_Pf_conj_forall_map
-- name    : Formalism.L2.SG.Pf.conj_forall_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:40:06.796784+00:00
-- url     : https://prove2.me/theorems/9dccf6c9-a290-57ea-ad18-926bdad938bd
-- title:
--   Pf: conj forall map
-- statement:
--   The Pf construction uses the conj forall map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L215-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L215-L227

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
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT)

theorem Formalism.L2.SG.Pf.conj_forall_map (n : S.V ≃ₗ[E] S.V) (U W : Submodule E S.V) :
    (∀ x ∈ U.map (β : S.V →ₗ[E] S.V), (β * n * β⁻¹) x - x ∈ W.map (β : S.V →ₗ[E] S.V)) ↔
      ∀ y ∈ U, n y - y ∈ W := by sorry
