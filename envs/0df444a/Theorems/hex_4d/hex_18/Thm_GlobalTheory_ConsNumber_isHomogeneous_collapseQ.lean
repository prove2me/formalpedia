-- Prove2me | Theorems.hex_4d.hex_18.Thm_GlobalTheory_ConsNumber_isHomogeneous_collapseQ
-- name    : GlobalTheory.ConsNumber.isHomogeneous_collapseQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:32:21.513891+00:00
-- url     : https://prove2.me/theorems/4d18641b-31ec-5ef0-9d28-61d4355f3df0
-- title:
--   Cons Number: is Homogeneous collapse Q
-- statement:
--   The Cons Number construction uses the is Homogeneous collapse Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousCollapseQ.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousCollapseQ.lean#L31-L44

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_76.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousCollapseQ
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.LatticeTransfer
open GlobalTheory GlobalTheory.ConsNumber
variable (D : D7) (N : ℕ)

theorem GlobalTheory.ConsNumber.isHomogeneous_collapseQ {d : ℕ} {G : MvPolynomial (Vm D.what₂.Tau N) ℚ}
    (hG : G.IsWeightedHomogeneous (wt D.what₂.Tau N) d) : (collapseQ D N G).IsHomogeneous d := by sorry
