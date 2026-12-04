-- Prove2me | Theorems.hex_62.hex_40.Thm_Formalism_L2_SG_Pf_IdBlocks2_TensIrr_form_scalar
-- name    : Formalism.L2.SG.Pf.IdBlocks2.TensIrr.form_scalar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T12:59:41.555001+00:00
-- url     : https://prove2.me/theorems/624032ee-d03e-555f-a528-1509522cb1c9
-- title:
--   Tens Irr: form scalar
-- statement:
--   The Tens Irr construction uses the form scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/DistinctWordsDistinctParameters.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/DistinctWordsDistinctParameters.lean#L15-L36

import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.TensIrr
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

theorem Formalism.L2.SG.Pf.IdBlocks2.TensIrr.form_scalar [FiniteDimensional ℂ U] [Nontrivial U] (A : Set (U →ₗ[ℂ] U))
    (hiso : ∀ a ∈ A, ∀ p q, ⟪a p, a q⟫_ℂ = ⟪p, q⟫_ℂ) (hsurj : ∀ a ∈ A, Function.Surjective a)
    (hirr : ∀ S : Submodule ℂ U, (∀ a ∈ A, ∀ x ∈ S, a x ∈ S) → S = ⊥ ∨ S = ⊤)
    (M : U →ₗ[ℂ] U) (hM : ∀ a ∈ A, ∀ p q, ⟪a p, M (a q)⟫_ℂ = ⟪p, M q⟫_ℂ) :
    ∃ c : ℂ, ∀ x, M x = c • x := by sorry
