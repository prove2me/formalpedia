-- Prove2me | Theorems.hex_4e.hex_b8.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Ibc_int_meas
-- name    : Formalism.MainNotions.LowestKTypeMultiplicity.Ibc_int_meas
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:25:30.7965+00:00
-- url     : https://prove2.me/theorems/4eb8c9eb-8521-52b8-ac04-8c15ad828b30
-- title:
--   Lowest KType Multiplicity: Ibc int meas
-- statement:
--   The Lowest KType Multiplicity construction uses the Ibc int meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L1288-L1302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L1288-L1302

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
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [FiniteDimensional ℂ Wp] [NormedAddCommGroup Wq]
  [NormedSpace ℂ Wq] [FiniteDimensional ℂ Wq]
open Classical

theorem Formalism.MainNotions.LowestKTypeMultiplicity.Ibc_int_meas (z z' : Fin (2 * r + k + 1) → ℂ) (c : ℂ) {π : Mx k r → (Wp →L[ℂ] Wp)}
    {π' : Mx k r → (Wq →L[ℂ] Wq)} {F : Mx k r → (Wq →L[ℂ] Wp)} (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hsec : IsSection k r z z' μsec) (hπ : ContinuousOn π (UWset k r z))
    (hπ' : ContinuousOn π' (UWset k r z')) (hF : ContinuousOn F (UH (Hpk k r))) (μ : Measure (Q4 k r)) [SFinite μ] :
    StronglyMeasurable (fun p : (Fin r → ℂ) × ℂ =>
      ∫ q, (Om z z' ×ˢ S4 z z').piecewise (Ibc z z' c π π' F μsec) 0 (p, q) ∂μ) := by sorry
