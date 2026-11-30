-- Prove2me | Theorems.hex_5b.hex_14.Thm_UpperTheory_V_Z_Sym_Loc_j_det
-- name    : UpperTheory.V.Z.Sym.Loc.j_det
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:22:37.614828+00:00
-- url     : https://prove2.me/theorems/5b14525c-948b-5aea-abd5-03c656935363
-- title:
--   Loc: j det
-- statement:
--   The Loc construction uses the j det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/ExistsOfGOrbNe.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/ExistsOfGOrbNe.lean#L29-L35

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

theorem UpperTheory.V.Z.Sym.Loc.j_det (j : Etau K τ →ₐ[K] Matrix (Fin 2) (Fin 2) K) (hj : (j ω).trace = τ) (x : Etau K τ) : (j x).det = QuadraticAlgebra.norm x := by sorry
