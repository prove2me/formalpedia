-- Prove2me | Theorems.hex_80.hex_c5.Thm_P2M_GlobalTheory_T_brauerNesbitt_exists_equiv_of_charpoly_eq__27ee3608111a
-- name    : P2M_GlobalTheory_T_brauerNesbitt_exists_equiv_of_charpoly_eq__27ee3608111a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:37:52.068156+00:00
-- url     : https://prove2.me/theorems/80c53212-1d6b-4e2b-9eaa-cf32b26ea3f6
-- title:
--   P2 M Global Theory T brauer Nesbitt exists equiv of charpoly eq  27ee3608111a: P2 M Global Theory T brauer Nesbitt exists equiv of charpoly eq  27ee3608111a
-- statement:
--   The P2 M Global Theory T brauer Nesbitt exists equiv of charpoly eq  27ee3608111a construction uses the P2 M Global Theory T brauer Nesbitt exists equiv of charpoly eq  27ee3608111a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BrauerNesbittExistsEquivOfCharpolyEqBindersStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BrauerNesbittExistsEquivOfCharpolyEqBindersStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittExistsEquivOfCharpolyEqHypotheses
import Mathlib
import Definitions.hex_ec.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittExistsEquivOfCharpolyEqBindersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_brauerNesbitt_exists_equiv_of_charpoly_eq__27ee3608111a : ∀ {k Γ V W : Type} [Field k] [Monoid Γ] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W] (ρ : Representation k Γ V) (σ : Representation k Γ W), ρ.IsSemisimpleRepresentation → σ.IsSemisimpleRepresentation → (∀ a : MonoidAlgebra k Γ, LinearMap.charpoly (ρ.asAlgebraHom a) = LinearMap.charpoly (σ.asAlgebraHom a)) → ∃ e : V ≃ₗ[k] W, ∀ g v, e (ρ g v) = σ g (e v) := by sorry

alias «GlobalTheory».«T».«brauerNesbitt_exists_equiv_of_charpoly_eq'» := P2M_GlobalTheory_T_brauerNesbitt_exists_equiv_of_charpoly_eq__27ee3608111a
