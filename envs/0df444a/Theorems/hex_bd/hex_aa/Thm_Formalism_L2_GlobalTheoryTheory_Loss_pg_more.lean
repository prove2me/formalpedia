-- Prove2me | Theorems.hex_bd.hex_aa.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pg_more
-- name    : Formalism.L2.GlobalTheoryTheory.Loss.pg_more
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:07:09.413377+00:00
-- url     : https://prove2.me/theorems/bdaa5fd0-ea74-5f00-8556-5b7b44e366e8
-- title:
--   Loss: pg more
-- statement:
--   The Loss construction uses the pg more property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L441-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L441-L448

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} {i0 : Fm.Ix x}

theorem Formalism.L2.GlobalTheoryTheory.Loss.pg_more (hx : Fm.x1 < x) (i i' : Fm.Ix x) (p n : ℕ) :
    (G.Cand (Fm.D x i) (Fm.L x i) Fm.GK p ↔ G.Cand (Fm.D x i') (Fm.L x i') Fm.GK p) ∧
    (G.Good (Fm.Gx x i) p ((Fm.Gx x i).bs (G.stepP (Fm.D x i) p) ((Fm.D x i).R.ofNat n)) ↔
      G.Good (Fm.Gx x i') p ((Fm.Gx x i').bs (G.stepP (Fm.D x i') p) ((Fm.D x i').R.ofNat n))) ∧
    addOrderOf (G.hP (Fm.D x i) p) = addOrderOf (G.hP (Fm.D x i') p) ∧
    G.rhoB (Fm.D x i) Fm.GK (Fm.L x i).sc = G.rhoB (Fm.D x i') Fm.GK (Fm.L x i').sc := by sorry
