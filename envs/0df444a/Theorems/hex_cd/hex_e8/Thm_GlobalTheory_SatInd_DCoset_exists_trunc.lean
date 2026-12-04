-- Prove2me | Theorems.hex_cd.hex_e8.Thm_GlobalTheory_SatInd_DCoset_exists_trunc
-- name    : GlobalTheory.SatInd.DCoset.exists_trunc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:31:05.714512+00:00
-- url     : https://prove2.me/theorems/cde8d561-bee4-5e53-b762-9eebed9897b0
-- title:
--   DCoset: exists trunc
-- statement:
--   The DCoset construction uses the exists trunc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryDoubleCosetFiniteLeftCosets.lean#L56-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryDoubleCosetFiniteLeftCosets.lean#L56-L100

import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_97.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDoubleCosetFiniteLeftCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd
noncomputable section
open GlobalTheory GlobalTheory.SatInd GlobalTheory.SatInd.DCoset
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.SatInd.DCoset.exists_trunc (ϖ : K)
    (hϖ : (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) ϖ =
      ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    {R : Set K} (hRf : R.Finite) (hRO : R ⊆ intL K)
    (hR : ∀ x ∈ intL K, ∃ r ∈ R, (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) (x - r) < 1) :
    ∀ N : ℕ, ∃ T : Set K, T.Finite ∧ T ⊆ intL K ∧ ∀ x ∈ intL K, ∃ t ∈ T,
      (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) (x - t) ≤
        (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) ϖ ^ N := by sorry
