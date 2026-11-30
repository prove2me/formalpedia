-- Prove2me | Theorems.hex_d2.hex_b9.Thm_UpperTheory_V_Z_Sym_Loc_CP_poly_mem
-- name    : UpperTheory.V.Z.Sym.Loc.CP.poly_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:44:43.382815+00:00
-- url     : https://prove2.me/theorems/d2b9e0dd-f4ed-539a-8e05-83f142901132
-- title:
--   CP: poly mem
-- statement:
--   The CP construction uses the poly mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/LatticeFrames/OmegaStar.lean#L69-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/LatticeFrames/OmegaStar.lean#L69-L81

import Definitions.hex_52.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_LatticeHomothetyOfEqUnimodular
import Definitions.hex_18.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Descent
import Definitions.hex_c1.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_OmegaStar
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
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}

theorem UpperTheory.V.Z.Sym.Loc.CP.poly_mem {W : Type} [AddCommGroup W] [Module K W] [Module O W] [IsScalarTower O K W] (M : Submodule O W) (N : W → W)
    (hN : ∀ x ∈ M, N x ∈ M) {r : O} (h1 : IsUnit r) (h2 : IsUnit (2 + r)) {x : W} (hx : x ∈ M) :
    (algebraMap O K r)⁻¹ • (x + N x) - (algebraMap O K r * (2 + algebraMap O K r))⁻¹ • (N (N x) - (algebraMap O K r ^ 2 - 2) • N x + x) ∈ M := by sorry
