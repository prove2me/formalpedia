-- Prove2me | Theorems.hex_a3.hex_90.Thm_UpperTheory_V_Z_Sym_Loc_isFix_mulE
-- name    : UpperTheory.V.Z.Sym.Loc.isFix_mulE
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:22:39.04825+00:00
-- url     : https://prove2.me/theorems/a390c5e2-f20d-54ad-a542-dbaa12a55fb2
-- title:
--   Loc: is Fix mul E
-- statement:
--   The Loc construction uses the is Fix mul E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/IsFixMapIff.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/IsFixMapIff.lean#L64-L73

import Definitions.hex_ad.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WTrans
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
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
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}

theorem UpperTheory.V.Z.Sym.Loc.isFix_mulE (c : K) (d m : EL Δ τ) (y : (EL Δ τ)ˣ) (S : Set (Sp Δ τ)) : IsFix O c d m (mulE O y '' S) ↔
    IsFix O c (d * sigL (y : EL Δ τ) * ((y⁻¹ : (EL Δ τ)ˣ) : EL Δ τ)) (m * (y : EL Δ τ) * star (sigL (y : EL Δ τ))) S := by sorry
