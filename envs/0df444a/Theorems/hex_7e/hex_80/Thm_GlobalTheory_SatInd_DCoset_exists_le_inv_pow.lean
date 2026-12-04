-- Prove2me | Theorems.hex_7e.hex_80.Thm_GlobalTheory_SatInd_DCoset_exists_le_inv_pow
-- name    : GlobalTheory.SatInd.DCoset.exists_le_inv_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:30:59.042516+00:00
-- url     : https://prove2.me/theorems/7e8052fc-7f9c-54f1-95ab-179182cff8db
-- title:
--   DCoset: exists le inv pow
-- statement:
--   The DCoset construction uses the exists le inv pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryDoubleCosetFiniteLeftCosets.lean#L102-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryDoubleCosetFiniteLeftCosets.lean#L102-L117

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

theorem GlobalTheory.SatInd.DCoset.exists_le_inv_pow (ϖ : K)
    (hϖ : (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) ϖ =
      ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) (x : K) :
    ∃ M : ℕ, (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) x ≤
      ((Valued.v : Valuation K (WithZero (Multiplicative ℤ))) ϖ)⁻¹ ^ M := by sorry
