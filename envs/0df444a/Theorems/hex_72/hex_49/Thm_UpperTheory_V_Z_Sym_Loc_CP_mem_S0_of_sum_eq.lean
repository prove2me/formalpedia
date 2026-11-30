-- Prove2me | Theorems.hex_72.hex_49.Thm_UpperTheory_V_Z_Sym_Loc_CP_mem_S0_of_sum_eq
-- name    : UpperTheory.V.Z.Sym.Loc.CP.mem_S0_of_sum_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:28:47.070435+00:00
-- url     : https://prove2.me/theorems/7249d942-5edf-54b6-9306-bc5a2f4e195c
-- title:
--   CP: mem S0 of sum eq
-- statement:
--   The CP construction uses the mem S0 of sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/LatticeFrames/IsUnimodularCliffordLatticeStabilizer.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/LatticeFrames/IsUnimodularCliffordLatticeStabilizer.lean#L35-L48

import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsPsi
import Definitions.hex_39.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_IsUnimodularCliffordLatticeStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
omit [IsDomain O] [IsDiscreteValuationRing O]

theorem UpperTheory.V.Z.Sym.Loc.CP.mem_S0_of_sum_eq {s : K} {β y₁ y₂ : Etau K τ} {Λ : Set (Etau K τ)} (h : ∀ b, b ∈ Λ ↔ ∃ p q : O, b = algebraMap O K p • y₁ + algebraMap O K q • y₂)
    {v : K × Etau K τ} : v ∈ S0 s β Λ ↔ psi s β v y₁ ∈ Λ ∧ psi s β v y₂ ∈ Λ := by sorry
