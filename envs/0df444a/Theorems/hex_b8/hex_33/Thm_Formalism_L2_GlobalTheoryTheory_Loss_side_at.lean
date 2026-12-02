-- Prove2me | Theorems.hex_b8.hex_33.Thm_Formalism_L2_GlobalTheoryTheory_Loss_side_at
-- name    : Formalism.L2.GlobalTheoryTheory.Loss.side_at
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:07:12.228998+00:00
-- url     : https://prove2.me/theorems/b83304b7-fbfa-5d1a-ad24-438fad1cf98d
-- title:
--   Loss: side at
-- statement:
--   The Loss construction uses the side at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L1199-L1209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L1199-L1209

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds Formalism.LFunctionChainParameters.LErr
variable {D : D7} {L : SizeData₂ D} {X : G.Inst D L} {K : G.Consts} {Cr C bo : ℝ} {P : Par}

theorem Formalism.L2.GlobalTheoryTheory.Loss.side_at (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ) (H : PtH X K Cr) (P : Par) (tie : ParTie P L K C bo Cr)
    (hbo : 0 ≤ bo) (hLa : 0 ≤ L.LaG) (hp0 : L.sc.p0 D.R.k ≤ L.sc.X') :
    (∀ t ∈ TTv D, 0 ≤ (ldAt X K C bo).at_ t ∧ (ldAt X K C bo).at_ t ≤ P.a * (1 + P.th)) ∧
    (∀ j ∈ SizeData₂.lifts D, ∀ t ∈ TTv D, ∀ p ∈ PsAt L, ∀ i ∈ (ldAt X K C bo).Iex j t p,
      Odd i ∧ P.wpp ≤ (ldAt X K C bo).wz j t p i) ∧
    (∀ j ∈ SizeData₂.lifts D, ∀ t ∈ TTv D, ∀ i ∈ (ldAt X K C bo).Id j t, 1 ≤ i ∧ 0 ≤ (ldAt X K C bo).wd j t i) ∧
    (∀ p ∈ PsAt L, (ldAt X K C bo).fl p ≤ flF P.C P.f P.N P.a p) ∧
    (∀ p ∈ PsAt L, (ldAt X K C bo).lo p ≤ loF P.C P.Sk P.a P.Xp P.Q₁ P.Q₂ P.lx P.La P.k (ldAt X K C bo).L₁ P.p₀ p) ∧
    (∀ p ∈ PsAt L, p < P.p₀ → P.K₀ ≤ (p : ℝ) ^ ((ldAt X K C bo).L₁ p - 1)) ∧
    P.Xpp = L.sc.X'' D.R.n ∧ P.a = L.sc.a ∧ P.Xp = L.sc.X' ∧ P.θ = L.sc.x ^ (-L.sc.eps) := by sorry
