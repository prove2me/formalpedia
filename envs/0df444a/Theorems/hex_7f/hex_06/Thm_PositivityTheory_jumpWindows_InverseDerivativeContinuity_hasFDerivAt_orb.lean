-- Prove2me | Theorems.hex_7f.hex_06.Thm_PositivityTheory_jumpWindows_InverseDerivativeContinuity_hasFDerivAt_orb
-- name    : PositivityTheory.jumpWindows.InverseDerivativeContinuity.hasFDerivAt_orb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:14:07.542611+00:00
-- url     : https://prove2.me/theorems/7f065c4c-329a-5505-bf1a-50dee3621863
-- title:
--   Inverse Derivative Continuity: has FDeriv At orb
-- statement:
--   The Inverse Derivative Continuity construction uses the has FDeriv At orb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/InverseDerivativeContinuity.lean#L217-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/InverseDerivativeContinuity.lean#L217-L235

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_22.hex_b4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_InverseDerivativeContinuity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.InverseDerivativeContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem PositivityTheory.jumpWindows.InverseDerivativeContinuity.hasFDerivAt_orb (π : CuspSub E a) (hπ : IsNormalised π) (ψ : π.V) :
    HasFDerivAt (orb (repI E a) (toXB π hπ ψ)) (LinearMap.toContinuousLinearMap (dL π hπ ψ)) (oneL E a) := by sorry
