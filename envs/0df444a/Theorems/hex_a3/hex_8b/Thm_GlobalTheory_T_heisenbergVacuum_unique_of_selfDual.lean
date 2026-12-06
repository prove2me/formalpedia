-- Prove2me | Theorems.hex_a3.hex_8b.Thm_GlobalTheory_T_heisenbergVacuum_unique_of_selfDual
-- name    : GlobalTheory.T.heisenbergVacuum_unique_of_selfDual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:36:20.244061+00:00
-- url     : https://prove2.me/theorems/a38b1a19-ab04-5646-abe0-a8977fb07f3c
-- title:
--   T: heisenberg Vacuum unique of self Dual
-- statement:
--   The T construction uses the heisenberg Vacuum unique of self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergVacuumUniqueOfSelfDualStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergVacuumUniqueOfSelfDualStatement.lean#L12-L13

import Mathlib
import Definitions.hex_34.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergVacuumUniqueOfSelfDual
import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_1d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergVacuumUniqueOfSelfDualStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heisenbergVacuum_unique_of_selfDual : ∀ {R X M : Type} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup M] [Module ℂ M] {σ : R →+* R} {w : R} {γ : X → X → ℂ} {W : X → M →ₗ[ℂ] M}, IsHeis σ w γ W → ∀ Λ : Submodule R X, SelfDual γ Λ → ∀ s : M, s ≠ 0 → Fixes W Λ s → Submodule.span ℂ (Set.range fun x => W x s) = ⊤ → ∀ v, Fixes W Λ v → ∃ c : ℂ, v = c • s := by sorry
