-- Prove2me | Theorems.hex_91.hex_97.Thm_GlobalTheory_ConsNumber_toR_collapseQ
-- name    : GlobalTheory.ConsNumber.toR_collapseQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:35:11.059077+00:00
-- url     : https://prove2.me/theorems/9197fd19-9270-5b5d-bd98-2e6074762992
-- title:
--   Cons Number: to R collapse Q
-- statement:
--   The Cons Number construction uses the to R collapse Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousCollapseQ.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousCollapseQ.lean#L46-L54

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_76.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousCollapseQ
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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

theorem GlobalTheory.ConsNumber.toR_collapseQ (G : MvPolynomial (Vm D.what₂.Tau N) ℚ) : toR (collapseQ D N G) = collapse D N (toR G) := by sorry
