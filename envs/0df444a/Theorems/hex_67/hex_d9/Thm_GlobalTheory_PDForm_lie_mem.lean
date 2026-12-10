-- Prove2me | Theorems.hex_67.hex_d9.Thm_GlobalTheory_PDForm_lie_mem
-- name    : GlobalTheory.PDForm.lie_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:16:13.702812+00:00
-- url     : https://prove2.me/theorems/67d95f25-7d3a-5f3b-8169-b6f076083965
-- title:
--   PDForm: lie mem
-- statement:
--   The PDForm construction uses the lie mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationContractionLieDerivativeDeRhamRules.lean#L89-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationContractionLieDerivativeDeRhamRules.lean#L89-L101

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_b4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationContractionLieDerivativeDeRhamRules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] (v : Derivation R B B)

theorem GlobalTheory.PDForm.lie_mem {j : ℕ} {x : DR R B} (hx : x ∈ ⋀[B]^j Ω[B⁄R]) : lie v x ∈ ⋀[B]^j Ω[B⁄R] := by sorry
