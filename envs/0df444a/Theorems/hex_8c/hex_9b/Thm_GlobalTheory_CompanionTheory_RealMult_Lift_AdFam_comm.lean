-- Prove2me | Theorems.hex_8c.hex_9b.Thm_GlobalTheory_CompanionTheory_RealMult_Lift_AdFam_comm
-- name    : GlobalTheory.CompanionTheory.RealMult.Lift.AdFam.comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:08:22.415344+00:00
-- url     : https://prove2.me/theorems/8c9b1579-05eb-5fa0-a0a4-0566c28d8298
-- title:
--   Ad Fam: comm
-- statement:
--   The Ad Fam construction uses the comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEvaluationOfMemAdjoin.lean#L165-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEvaluationOfMemAdjoin.lean#L165-L174

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_17.hex_28.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_RhoSurj
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_eb.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEvaluationOfMemAdjoin
import Theorems.hex_76.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx8_Sm_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.Lift
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
open CompanionTheory.D.DSIC (KRel KUnit KStab)
open CompanionTheory.D.LK (ev allT)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealMult.Lift.AdFam.comm {ι : Type} [Fintype ι] {w : ι → FreeAlgebra ℂ (Lt n)}
    {M : Fin n → Fin n → Matrix ι ι ℂ} (h : AdFam w M) {V : Type} [AddCommGroup V] [Module ℂ V]
    {E1 E2 : Fin n → Fin n → Module.End ℂ V} (hE : Pair2 E1 E2) (c d : Fin n) (t : ι → ℂ) :
    (E1 c d + E2 c d) * ev2 E1 E2 (∑ i, t i • w i) - ev2 E1 E2 (∑ i, t i • w i) * (E1 c d + E2 c d) =
      ev2 E1 E2 (∑ j, (M c d *ᵥ t) j • w j) := by sorry
