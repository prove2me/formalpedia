-- Prove2me | Theorems.hex_d6.hex_b2.Thm_UpperTheory_V_Z_Kato_Nb_aU_mod
-- name    : UpperTheory.V.Z.Kato.Nb.aU_mod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T17:55:17.777292+00:00
-- url     : https://prove2.me/theorems/d6b26114-699d-5a73-9fcd-0129a10d301c
-- title:
--   Nb: a U mod
-- statement:
--   The Nb construction uses the a U mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/NatCastNeOfCop.lean#L96-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/NatCastNeOfCop.lean#L96-L102

import Definitions.hex_08.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
import Definitions.hex_9c.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_NatCastNeOfCop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix Classical
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.Kd.K4
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Nb

theorem UpperTheory.V.Z.Kato.Nb.aU_mod {l L N : ℕ} (hL : 1 ≤ L) (x : ZMod N) :
    ((aU l L N x 0 : ℤ) : ZMod l) = N ∧ ((aU l L N x 1 : ℤ) : ZMod l) = 0 := by sorry
