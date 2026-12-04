-- Prove2me | Theorems.hex_a2.hex_1e.Thm_GlobalTheory_GKClosure_topologicalClosure_inf_kFinVec
-- name    : GlobalTheory.GKClosure.topologicalClosure_inf_kFinVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:29:51.15458+00:00
-- url     : https://prove2.me/theorems/a21ed529-87fe-5ad1-9c0d-fbe6013a757f
-- title:
--   GKClosure: topological Closure inf k Fin Vec
-- statement:
--   The GKClosure construction uses the topological Closure inf k Fin Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ClosureGKSubmodule.lean#L73-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ClosureGKSubmodule.lean#L73-L91

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteCoefficientsAnalytic
import Definitions.hex_0e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleUnitaryKFiniteStatement
import Definitions.hex_fb.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KFiniteOrthogonalComplement
import Definitions.hex_fa.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothIntertwinerExtension
import Definitions.hex_0e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClosureGKSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.GKClosure
open GlobalTheory.MatrixCoeffAgree
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.GKClosure.topologicalClosure_inf_kFinVec [CompleteSpace H] (hπ : IsAdmRep ε π) {Y : Submodule ℂ H}
    (hle : Y ≤ kFinVec ε π) (hY : IsKStableOn ε π Y) : Y.topologicalClosure ⊓ kFinVec ε π = Y := by sorry
