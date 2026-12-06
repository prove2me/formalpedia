-- Prove2me | Theorems.hex_d2.hex_72.Thm_GlobalTheory_T_generated_subsheaf_le_ideal_power
-- name    : GlobalTheory.T.generated_subsheaf_le_ideal_power
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:10:33.079422+00:00
-- url     : https://prove2.me/theorems/d2729841-d91e-5e60-8f50-48c60126b220
-- title:
--   T: generated subsheaf le ideal power
-- statement:
--   The T construction uses the generated subsheaf le ideal power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneratedSubsheafLeIdealPowerStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneratedSubsheafLeIdealPowerStatement.lean#L7-L8

import Mathlib
import Definitions.hex_08.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafLeIdealPower
import Mathlib
import Definitions.hex_48.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenHom
import Definitions.hex_9f.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafLeIdealPowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.TwGen
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.generated_subsheaf_le_ideal_power : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] {H : ReciprocityTheory.ChartRestriction.G.Semi.LB X} (hH : H.IsLB) {P : X.Modules}, P.IsQuasicoherent → ∀ (n : ℤ) (m : ℕ) (c : Γ(GlobalTheory.twistZ P H n, ⊤)), c ∈ twPow I H n P m → genSub hH n c ≤ powSub I P m := by sorry
