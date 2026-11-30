-- Prove2me | Theorems.hex_d2.hex_cc.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_eq_zero_of_form
-- name    : GlobalTheory.CompanionTheory.HopfC.Wedge.eq_zero_of_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:00:32.409361+00:00
-- url     : https://prove2.me/theorems/d2ccc25e-a911-5036-b1ca-286c448a7245
-- title:
--   Wedge: eq zero of form
-- statement:
--   The Wedge construction uses the eq zero of form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionLoweringDerivationFormula.lean#L24-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionLoweringDerivationFormula.lean#L24-L41

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_f8.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormula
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.Wedge
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

theorem GlobalTheory.CompanionTheory.HopfC.Wedge.eq_zero_of_form {g : ℕ} (b : Module.Basis (Fin g) R V) (t : ⋀[R]^2 V)
    (h : ∀ l l', form l l' t = 0) : t = 0 := by sorry
