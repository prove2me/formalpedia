-- Prove2me | Theorems.hex_8b.hex_ff.Thm_Formalism_L2_AlgTh_KerJet_cnt_comp_perm
-- name    : Formalism.L2.AlgTh.KerJet.cnt_comp_perm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:03.05314+00:00
-- url     : https://prove2.me/theorems/8bfff964-cfe1-5a3c-a05d-20dec45069f1
-- title:
--   Ker Jet: cnt comp perm
-- statement:
--   The Ker Jet construction uses the cnt comp perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/KerJet.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/KerJet.lean#L27-L30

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

theorem Formalism.L2.AlgTh.KerJet.cnt_comp_perm {k : ℕ} (g : Fin k → n) (σ : Equiv.Perm (Fin k)) : cntVec (g ∘ σ) = cntVec g := by sorry
