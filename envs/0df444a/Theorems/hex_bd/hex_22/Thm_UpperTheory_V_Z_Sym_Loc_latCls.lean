-- Prove2me | Theorems.hex_bd.hex_22.Thm_UpperTheory_V_Z_Sym_Loc_latCls
-- name    : UpperTheory.V.Z.Sym.Loc.latCls
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:21:06.102827+00:00
-- url     : https://prove2.me/theorems/bd222093-d9de-5a33-99d9-51c4c902146c
-- title:
--   Loc: lat Cls
-- statement:
--   The Loc construction uses the lat Cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/LocalOrbitCounts/LatCls.lean#L173-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/LocalOrbitCounts/LatCls.lean#L173-L238

import Definitions.hex_1b.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_NormOneIsCoboundaryUnramifiedQuadratic
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc

theorem UpperTheory.V.Z.Sym.Loc.latCls :
    ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] (Δ τ : K), IsLoc O Δ → τ ^ 2 - 4 ≠ 0 →
    ∀ S : Set (Etau K τ), IsLat O τ S → ∃ (y : (Etau K τ)ˣ) (x : Etau K τ), x.im ≠ 0 ∧ QuadraticAlgebra.trace x ∈ (algebraMap O K).range ∧
    QuadraticAlgebra.norm x ∈ (algebraMap O K).range ∧ S = ((y : Etau K τ) * ·) '' (Submodule.span O {1, x} : Submodule O (Etau K τ)) := by sorry
