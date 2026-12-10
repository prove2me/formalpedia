-- Prove2me | Theorems.hex_70.hex_93.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_padicVal_expFact_le__d731e15c4e87
-- name    : P2M_Formalism_MainNotions_Proposition5Numerics_padicVal_expFact_le__d731e15c4e87
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:58:57.966348+00:00
-- url     : https://prove2.me/theorems/70934d48-e9bd-5ba7-9163-b1c4bc5a0d34
-- title:
--   P2 M Formalism Main Notions Proposition5 Numerics padic Val exp Fact le  d731e15c4e87: P2 M Formalism Main Notions Proposition5 Numerics padic Val exp Fact le  d731e15c4e87
-- statement:
--   The P2 M Formalism Main Notions Proposition5 Numerics padic Val exp Fact le  d731e15c4e87 construction uses the P2 M Formalism Main Notions Proposition5 Numerics padic Val exp Fact le  d731e15c4e87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/FactorLeProductSeven.lean#L90-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/FactorLeProductSeven.lean#L90-L110

import Definitions.hex_a0.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickVal
import Definitions.hex_b8.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DigAbs
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_be.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_FactorLeProductSeven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory

theorem P2M_Formalism_MainNotions_Proposition5Numerics_padicVal_expFact_le__d731e15c4e87 (p : ℕ) [hp : Fact p.Prime] {ι : Type} [Fintype ι] {k : ℕ} (d : ι → ℕ)
    (α : ι × Fin k →₀ ℕ) (hα : ∀ s, multideg α s = d s) :
    padicValNat p (expFact α) ≤ padicValNat p (∏ s, (d s).factorial) := by sorry

alias «Formalism».«MainNotions».«Proposition5Numerics».«padicVal_expFact_le'» := P2M_Formalism_MainNotions_Proposition5Numerics_padicVal_expFact_le__d731e15c4e87
