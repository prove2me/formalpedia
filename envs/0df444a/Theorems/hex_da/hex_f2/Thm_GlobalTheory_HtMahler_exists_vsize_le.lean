-- Prove2me | Theorems.hex_da.hex_f2.Thm_GlobalTheory_HtMahler_exists_vsize_le
-- name    : GlobalTheory.HtMahler.exists_vsize_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:57:53.973574+00:00
-- url     : https://prove2.me/theorems/daf2e6b8-d1e5-50b6-bd6d-1c8209a343d9
-- title:
--   Ht Mahler: exists vsize le
-- statement:
--   The Ht Mahler construction uses the exists vsize le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryQuotientHeightLeOfNoShortVector.lean#L197-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryQuotientHeightLeOfNoShortVector.lean#L197-L238

import Mathlib
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicVectorSizeSeenOrthogonalSummandLe
import Definitions.hex_a0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeigh
import Definitions.hex_50.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicUnitaryEveryPointHasCuspScale
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointNearCuspScale
import Definitions.hex_ea.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_QuantitativeMahlerCriterionUnitaryGroup
import Definitions.hex_5b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryGroupTwoModelsRationalRealUnipotentDictio
import Definitions.hex_f6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightLeOfNoShortVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HtMahler
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth Formalism.MainNotions.S Formalism.IndefR.Eqv GlobalTheory.CuspGeo
open scoped NNReal TensorProduct
variable {D : D7}

theorem GlobalTheory.HtMahler.exists_vsize_le (V : HSp D) (fr : UI.Frames D V) (B : ℝ) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (y : (UI.instV fr).Ginf) (b : GA D V), GlobalTheory.Grow.height V b ≤ B → ∀ u : Fin V.rank → D.host.E,
      (∀ i, IsIntegral ℤ (u i)) → u ≠ 0 → ‖vec (UI.instV fr) y u‖ ≤ 1 →
        vsize (seen V (UI.brg fr (y, 1) * b) u) ≤ A * ‖vec (UI.instV fr) y u‖ := by sorry
