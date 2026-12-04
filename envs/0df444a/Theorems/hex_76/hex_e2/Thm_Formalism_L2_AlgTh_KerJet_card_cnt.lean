-- Prove2me | Theorems.hex_76.hex_e2.Thm_Formalism_L2_AlgTh_KerJet_card_cnt
-- name    : Formalism.L2.AlgTh.KerJet.card_cnt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:37.63053+00:00
-- url     : https://prove2.me/theorems/76e258cb-5faa-5caf-b2f2-a54d770f6e9b
-- title:
--   Ker Jet: card cnt
-- statement:
--   The Ker Jet construction uses the card cnt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/KerJet.lean#L32-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/KerJet.lean#L32-L67

import Definitions.hex_2b.hex_4f.Def_Formalism_LocalToGlobal_AlgebraicTheory_DefsKer
import Definitions.hex_fc.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_IteratedDerivLine
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
import Theorems.hex_c1.hex_30.Thm_Formalism_L2_Th1_H_cntVec_apply
import Theorems.hex_c9.hex_ca.Thm_Formalism_L2_Th1_H_taylorMv_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (taylorMv cntVec cntVec_apply taylorMv_coeff)
open Formalism.L2.Ker (DVar VCx coordX derivAt0)
open Formalism.DworkPowerSeriesWeights (mfact)
open Formalism.L2.AlgTh.KerJet
variable {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.L2.AlgTh.KerJet.card_cnt {k : ℕ} (g : Fin k → n) :
    (Finset.univ.filter fun f : Fin k → n => cntVec f = cntVec g).card * ∏ i, (cntVec g i).factorial =
      k.factorial := by sorry
