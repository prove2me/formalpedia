-- Prove2me | Theorems.hex_a5.hex_8e.Thm_GlobalTheory_Adelic_isIso_of_ringEquiv_rat
-- name    : GlobalTheory.Adelic.isIso_of_ringEquiv_rat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:10:45.198487+00:00
-- url     : https://prove2.me/theorems/a58e12c8-4555-5e43-b6c3-3b6e7ea7c7b7
-- title:
--   Adelic: is Iso of ring Equiv rat
-- statement:
--   The Adelic construction uses the is Iso of ring Equiv rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerConstantCoeffEqSpan.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerConstantCoeffEqSpan.lean#L15-L20

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerConstantCoeffEqSpan
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt GlobalTheory.ProjSpace

theorem GlobalTheory.Adelic.isIso_of_ringEquiv_rat {Z : Scheme.{0}} [IsAffine Z] (f : Z ⟶ Sp ℚ) (e : Γ(Z, ⊤) ≃+* ℚ) : IsIso f := by sorry
