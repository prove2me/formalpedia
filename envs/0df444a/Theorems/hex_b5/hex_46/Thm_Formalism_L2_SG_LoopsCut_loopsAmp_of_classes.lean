-- Prove2me | Theorems.hex_b5.hex_46.Thm_Formalism_L2_SG_LoopsCut_loopsAmp_of_classes
-- name    : Formalism.L2.SG.LoopsCut.loopsAmp_of_classes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:47:07.257041+00:00
-- url     : https://prove2.me/theorems/b546773b-bdc7-58af-a89f-d18c7e568045
-- title:
--   Loops Cut: loops Amp of classes
-- statement:
--   The Loops Cut construction uses the loops Amp of classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LoopsCut.lean#L87-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LoopsCut.lean#L87-L110

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_37.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyGenusBoundOfSiegelRatio
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc
  Formalism.FourierDecayAlt
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopsCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] (X : PB.Terms τ Rw I H H₁)

theorem Formalism.L2.SG.LoopsCut.loopsAmp_of_classes (A C : ℝ) (k r f : ℕ) (b g v Gam : ℝ) (Xi : ℕ → ℝ) (dd : ℝ)
    (hG : 0 ≤ X.Gam1) (hv : Summable (fun t => ‖X.vec t‖)) (hk : ∀ t t', X.s0 t t' ≤ k)
    (hS : ∀ s, 2 ≤ s → s ≤ k → ClassLe X (bigS X s) (A * rowS C k r f s b g v Gam Xi * dd))
    (h1 : ClassLe X (X.nsc X.genSet) (A * oneT C k r f b g Gam * dd)) :
    RowsOther.LoopsAmp X A C k r f b g v Gam Xi dd := by sorry
