-- Prove2me | Theorems.hex_50.hex_5d.Thm_UpperTheory_V_Z_Kato_Nb_natCast_ne_of_cop
-- name    : UpperTheory.V.Z.Kato.Nb.natCast_ne_of_cop
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T17:58:03.784618+00:00
-- url     : https://prove2.me/theorems/505dfad9-7faa-51f2-8290-35dfc93b8c33
-- title:
--   Nb: nat Cast ne of cop
-- statement:
--   The Nb construction uses the nat Cast ne of cop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/NatCastNeOfCop.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/NatCastNeOfCop.lean#L70-L73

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

theorem UpperTheory.V.Z.Kato.Nb.natCast_ne_of_cop {l N : ℕ} (hl : l.Prime) (hc : Nat.Coprime l N) : (N : ZMod l) ≠ 0 := by sorry
