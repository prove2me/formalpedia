-- Prove2me | Theorems.hex_83.hex_77.Thm_UpperTheory_V_Z_Sym_Loc_isIntegral_star
-- name    : UpperTheory.V.Z.Sym.Loc.isIntegral_star
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:21:06.980041+00:00
-- url     : https://prove2.me/theorems/83773606-9c0e-515f-93f8-01c14beab383
-- title:
--   Loc: is Integral star
-- statement:
--   The Loc construction uses the is Integral star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/CintIdx.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/CintIdx.lean#L19-L24

import Definitions.hex_1b.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_NormOneIsCoboundaryUnramifiedQuadratic
import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K}

theorem UpperTheory.V.Z.Sym.Loc.isIntegral_star {x : Etau K τ} (hx : IsIntegral O x) : IsIntegral O (star x) := by sorry
