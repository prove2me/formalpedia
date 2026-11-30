-- Prove2me | Theorems.hex_ae.hex_9c.Thm_GlobalTheory_LipschitzCovol_covolume_latOf
-- name    : GlobalTheory.LipschitzCovol.covolume_latOf
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:07:34.452251+00:00
-- url     : https://prove2.me/theorems/ae9c0fd1-3824-47cf-a919-15091f8c27d5
-- title:
--   Lipschitz Covol: covolume lat Of
-- statement:
--   The Lipschitz Covol construction uses the covolume lat Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeFractionalIdealRealLatticeImage.lean#L78-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeFractionalIdealRealLatticeImage.lean#L78-L100

import Definitions.hex_05.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RembApply
import Definitions.hex_07.hex_46.Def_Formalism_LatticeTheta_Statement
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeFractionalIdealRealLatticeImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField nonZeroDivisors MeasureTheory GlobalTheory.LipschitzTR GlobalTheory.IndefiniteRowSideFullHecke.TraceDualDifferent
open scoped FourierTransform RealInnerProductSpace
noncomputable section
open scoped Classical
open GlobalTheory.LipschitzCovol

theorem GlobalTheory.LipschitzCovol.covolume_latOf : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    (N : FractionalIdeal (𝓞 F)⁰ F), N ≠ 0 → ∀ [DiscreteTopology (latOf N)] [IsZLattice ℝ (latOf N)],
    ZLattice.covolume (latOf N) = covol N := by sorry
