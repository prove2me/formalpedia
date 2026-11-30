-- Prove2me | Theorems.hex_7b.hex_36.Thm_Formalism_L2_SG_Pf_conj_isAutLam
-- name    : Formalism.L2.SG.Pf.conj_isAutLam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:40:07.485717+00:00
-- url     : https://prove2.me/theorems/7b3695fb-7e33-5431-8d55-4a85bc851c17
-- title:
--   Pf: conj is Aut Lam
-- statement:
--   The Pf construction uses the conj is Aut Lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L211-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L211-L213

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
include hβ

theorem Formalism.L2.SG.Pf.conj_isAutLam (n : S.V ≃ₗ[E] S.V) (Λ : Submodule (𝓞 E) S.V) :
    IsAutLam S (Formalism.HermitianLatticesTheory.gmap β Λ) (β * n * β⁻¹) ↔ IsAutLam S Λ n := by sorry
