-- Prove2me | Theorems.hex_72.hex_37.Thm_UpperTheory_V_Z_Sym_Loc_One_splitS
-- name    : UpperTheory.V.Z.Sym.Loc.One.splitS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:24:20.302201+00:00
-- url     : https://prove2.me/theorems/72374924-3cd4-5e41-bec0-575b2a66192d
-- title:
--   One: split S
-- statement:
--   The One construction uses the split S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/SplitUnitElements/SplitS.lean#L6-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/SplitUnitElements/SplitS.lean#L6-L62

import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Definitions.hex_18.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Descent
import Definitions.hex_49.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_SplitUnitElements_SplitS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra Matrix UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc

theorem UpperTheory.V.Z.Sym.Loc.One.splitS :
    ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] (Δ τ : K), IsLoc O Δ →
        τ ∈ (algebraMap O K).range → (∃ u : Oˣ, algebraMap O K u = 2 - τ) → ∀ (c : K) (d m : EL Δ τ), IsDat c d m → ∀ S : Set (Sp Δ τ), IsFix O c d m S →
        (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧ (∀ x ∈ S, ∀ r : Lsq K Δ, IsInt O r → r • x ∈ S) ∧ (∀ x ∈ S, ((x.1, 0) : Sp Δ τ) ∈ S) ∧
        ∀ x ∈ S, ∀ v : Etau K τ, v.re ∈ (algebraMap O K).range → v.im ∈ (algebraMap O K).range → ((0, ofE Δ v * x.2) : Sp Δ τ) ∈ S := by sorry
