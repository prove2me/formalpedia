-- Prove2me | Theorems.hex_a6.hex_f7.Thm_GlobalTheory_CotUniv_lie_nsmul
-- name    : GlobalTheory.CotUniv.lie_nsmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T12:27:13.188364+00:00
-- url     : https://prove2.me/theorems/a6f732e0-54c5-49ce-b157-f82587e2ecbf
-- title:
--   Cot Univ: lie nsmul
-- statement:
--   The Cot Univ construction uses the lie nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/UniversalDerivation.lean#L170-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/UniversalDerivation.lean#L170-L173

import Mathlib
import Definitions.hex_06.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FstHomCompSqzOfLeibniz
import Definitions.hex_a7.hex_d6.Def_ReciprocityTheory_DualLattices_EvCotStatement
import Definitions.hex_bc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_UniversalDerivation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct IsLocalRing Matrix ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2
open GlobalTheory GlobalTheory.CotUniv
variable {O : Type} [CommRing O] {p g : ℕ} {M : Type} [AddCommGroup M] [Module O M]

theorem GlobalTheory.CotUniv.lie_nsmul (x : LieDualModP p O g) : p • x = 0 := by sorry
