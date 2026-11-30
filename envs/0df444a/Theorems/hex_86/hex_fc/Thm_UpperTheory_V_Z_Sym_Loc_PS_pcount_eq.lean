-- Prove2me | Theorems.hex_86.hex_fc.Thm_UpperTheory_V_Z_Sym_Loc_PS_pcount_eq
-- name    : UpperTheory.V.Z.Sym.Loc.PS.pcount_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:26:22.324764+00:00
-- url     : https://prove2.me/theorems/86fca565-f1f5-59e6-98ad-bf8b6b906401
-- title:
--   PS: pcount eq
-- statement:
--   The PS construction uses the pcount eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/IrreducibleParity/NotEvenIrr.lean#L168-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/IrreducibleParity/NotEvenIrr.lean#L168-L221

import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Definitions.hex_02.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WCard
import Definitions.hex_22.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QuadraticTorusFixedVerticesFinite
import Definitions.hex_ff.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsLatticeIffFixedPointQuadraticTorus
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_NotEvenIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
variable [IsDomain O] [IsDiscreteValuationRing O] {Δ : K}

theorem UpperTheory.V.Z.Sym.Loc.PS.pcount_eq (L : IsLoc O Δ) (hτ : τ ^ 2 - 4 ≠ 0) (t : Kˣ) (a b : (Etau K τ)ˣ)
    (h1 : ∀ y : (Etau K τ)ˣ, ∃ z, ∃ c ∈ Cint O τ, y = a * c * z ^ 2 ∨ y = b * c * z ^ 2)
    (h2 : ∀ z : (Etau K τ)ˣ, z ^ 2 * a * b⁻¹ ∈ Cint O τ → z ∈ Cint O τ) :
    pcount O τ t = ((Gs O τ t a ∪ Gs O τ t b).ncard : ℂ) := by sorry
