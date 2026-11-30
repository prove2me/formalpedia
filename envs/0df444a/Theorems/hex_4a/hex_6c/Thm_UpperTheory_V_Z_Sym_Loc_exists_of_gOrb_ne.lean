-- Prove2me | Theorems.hex_4a.hex_6c.Thm_UpperTheory_V_Z_Sym_Loc_exists_of_gOrb_ne
-- name    : UpperTheory.V.Z.Sym.Loc.exists_of_gOrb_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:22:30.539142+00:00
-- url     : https://prove2.me/theorems/4a6c01cf-a7d6-5721-9f4a-b24bda4a29d1
-- title:
--   Loc: exists of g Orb ne
-- statement:
--   The Loc construction uses the exists of g Orb ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/ExistsOfGOrbNe.lean#L49-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/ExistsOfGOrbNe.lean#L49-L85

import Definitions.hex_0f.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FzkLaw
import Definitions.hex_17.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsOfGOrbNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K}

theorem UpperTheory.V.Z.Sym.Loc.exists_of_gOrb_ne {j : Etau K τ →ₐ[K] Matrix (Fin 2) (Fin 2) K} (hj : (j ω).trace = τ) {χ : Kˣ →* ℂˣ} {z : (Etau K τ)ˣ} (h : gOrb O j χ z ≠ 0) :
    ∃ (s : Kˣ) (u : Oˣ) (t : O), QuadraticAlgebra.norm (z : Etau K τ) = algebraMap O K u * (s : K) ^ 2 ∧
      QuadraticAlgebra.trace (z : Etau K τ) = s * algebraMap O K t := by sorry
