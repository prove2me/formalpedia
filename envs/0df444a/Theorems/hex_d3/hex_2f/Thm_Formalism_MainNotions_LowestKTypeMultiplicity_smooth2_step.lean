-- Prove2me | Theorems.hex_d3.hex_2f.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_smooth2_step
-- name    : Formalism.MainNotions.LowestKTypeMultiplicity.smooth2_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:03:45.31015+00:00
-- url     : https://prove2.me/theorems/d32f92d1-7e75-487e-9e75-5d019f10c287
-- title:
--   Lowest KType Multiplicity: smooth2 step
-- statement:
--   The Lowest KType Multiplicity construction uses the smooth2 step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L110-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L110-L160

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [-instance] instTopologicalSpaceMatrix
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.MainNotions.LowestKTypeMultiplicity.smooth2_step (H X : Matrix (Fin n) (Fin n) ℂ)
    (hexp : ∀ t : ℝ, inUH H (NormedSpace.exp ((t : ℂ) • X)))
    (hmul : ∀ a b, inUH H a → inUH H b → inUH H (a * b))
    {Ψ : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ → E} (hΨ : Smooth2 H Ψ) :
    (∀ p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ, inUH H p.1 → inUH H p.2 →
      DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, p.2 * NormedSpace.exp ((t : ℂ) • X))) 0) ∧
    Smooth2 H (fun p => deriv (fun t : ℝ => Ψ (p.1, p.2 * NormedSpace.exp ((t : ℂ) • X))) 0) := by sorry
