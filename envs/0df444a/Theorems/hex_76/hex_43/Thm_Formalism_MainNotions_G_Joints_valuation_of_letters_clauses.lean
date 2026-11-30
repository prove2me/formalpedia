-- Prove2me | Theorems.hex_76.hex_43.Thm_Formalism_MainNotions_G_Joints_valuation_of_letters_clauses
-- name    : Formalism.MainNotions.G.Joints.valuation_of_letters_clauses
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:53:12.545968+00:00
-- url     : https://prove2.me/theorems/7643cad1-76fb-4db5-8f7a-b489aa2fcaf5
-- title:
--   Joints: valuation of letters clauses
-- statement:
--   The Joints construction uses the valuation of letters clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/Joints.lean#L337-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/Joints.lean#L337-L398

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.G.Joints.valuation_of_letters_clauses (D : Formalism.BasicNotions.D7) (hL : Formalism.MainNotions.CovariantDegrees.DerivativeValuationBound D) (K : Type) [Field K] (ι : Type) [Fintype ι]
    (LL : Letters ι) (r : ℕ) [NeZero r] (S : Set ι) :
    (∀ (i : ι) (a : Fin r),
      (LL.vec i = true → Formalism.MainNotions.PlaneGramData.geZ (valS LL S (X (i, a) : MvPolynomial (ι × Fin r) K)) 0) ∧
      (LL.vec i = false → Formalism.MainNotions.PlaneGramData.geZ (valS LL S (X (i, a) : MvPolynomial (ι × Fin r) K)) (-1))) ∧
    (∀ (i : ι) (be : Fin r → ℕ) (F : MvPolynomial (ι × Fin r) K),
      (LL.vec i = true →
        valS LL S F ≤ valS LL S (divDer (Formalism.MainNotions.PlaneGramData.atLetter i be) F) + (((∑ a, be a : ℕ) : ℤ) : WithTop ℤ)) ∧
      (LL.vec i = false → valS LL S F ≤ valS LL S (divDer (Formalism.MainNotions.PlaneGramData.atLetter i be) F))) := by sorry
