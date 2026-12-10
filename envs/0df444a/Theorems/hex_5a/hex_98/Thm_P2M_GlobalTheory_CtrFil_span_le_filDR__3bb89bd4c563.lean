-- Prove2me | Theorems.hex_5a.hex_98.Thm_P2M_GlobalTheory_CtrFil_span_le_filDR__3bb89bd4c563
-- name    : P2M_GlobalTheory_CtrFil_span_le_filDR__3bb89bd4c563
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T06:12:36.301547+00:00
-- url     : https://prove2.me/theorems/5a987475-b247-548e-9027-5e69bda2db62
-- title:
--   P2 M Global Theory Ctr Fil span le fil DR  3bb89bd4c563: P2 M Global Theory Ctr Fil span le fil DR  3bb89bd4c563
-- statement:
--   The P2 M Global Theory Ctr Fil span le fil DR  3bb89bd4c563 construction uses the P2 M Global Theory Ctr Fil span le fil DR  3bb89bd4c563 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L82-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L82-L82

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_99.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDividedPowerFiltrationSuccLeStatement
import Definitions.hex_94.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContractionLieDerivativeDivPowerCompatFiltration
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.CtrFil
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {J : Ideal B} (δ : DividedPowers J)
  (v : Derivation R B B)

theorem P2M_GlobalTheory_CtrFil_span_le_filDR__3bb89bd4c563 (n : ℕ) : Ideal.span (algebraMap B (DR R B) '' fil δ n) ≤ filDR R δ n := by sorry

alias «GlobalTheory».«CtrFil».«span_le_filDR'» := P2M_GlobalTheory_CtrFil_span_le_filDR__3bb89bd4c563
