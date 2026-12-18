-- Prove2me | Theorems.hex_c0.hex_98.Thm_GlobalTheory_T_frobenius_presentation_exists
-- name    : GlobalTheory.T.frobenius_presentation_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:09:53.927558+00:00
-- url     : https://prove2.me/theorems/c0983d56-33ea-531e-98c4-630086676c93
-- title:
--   T: frobenius presentation exists
-- statement:
--   The T construction uses the frobenius presentation exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPresentationExistsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPresentationExistsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_27.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPresentationExists
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_d3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPresentationExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobFilt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frobenius_presentation_exists : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), ∀ (g : Γ(B.X, ⊤)), IsRootOfP p g p → ∀ R : Pres B, R.r = 1 → Kills g R.mod → ∃ R' : Pres B, IsFrob p R.mod R'.mod := by sorry
