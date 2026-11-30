-- Prove2me | Theorems.hex_97.hex_6b.Thm_Formalism_L2_GlobalTheoryTheory_Loss_sum_places
-- name    : Formalism.L2.GlobalTheoryTheory.Loss.sum_places
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:31:40.702262+00:00
-- url     : https://prove2.me/theorems/976b8ed8-55bb-59a2-a466-6a1f1d074fe9
-- title:
--   Loss: sum places
-- statement:
--   The Loss construction uses the sum places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L107-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L107-L132

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_6b.hex_c8.Thm_Formalism_MainNotions_Lnk_Mod_sum_places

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)

theorem Formalism.L2.GlobalTheoryTheory.Loss.sum_places (S : Finset D.what₂.places.Pl) (Q : Finset ℕ) (h : ℕ → ℝ) (hQ : ∀ p ∈ Q, p.Prime)
    (hin : ∀ p ∈ Q, ∀ w, D.what₂.places.resChar w = p → w ∈ S)
    (hout : ∀ w ∈ S, D.what₂.places.resChar w ∉ Q → h (D.what₂.places.resChar w) = 0) :
    ∑ w ∈ S, Lnk.lE w * h (D.what₂.places.resChar w) = ∑ p ∈ Q, Real.log p * h p := by sorry
