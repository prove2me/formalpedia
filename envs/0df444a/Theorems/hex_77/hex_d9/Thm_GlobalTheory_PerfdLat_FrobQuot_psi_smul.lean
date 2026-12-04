-- Prove2me | Theorems.hex_77.hex_d9.Thm_GlobalTheory_PerfdLat_FrobQuot_psi_smul
-- name    : GlobalTheory.PerfdLat.FrobQuot.psi_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:30:42.246492+00:00
-- url     : https://prove2.me/theorems/77d9c863-bb8e-502b-ba45-260085938a98
-- title:
--   Frob Quot: psi smul
-- statement:
--   The Frob Quot construction uses the psi smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSuccSubOneDvd.lean#L211-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSuccSubOneDvd.lean#L211-L223

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_13.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccSubOneDvd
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
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.FrobQuot
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)

theorem GlobalTheory.PerfdLat.FrobQuot.psi_smul (r : ℕ) (a : S.R) (q : QQ D c (r + 1)) : psi D c r (a • q) = a ^ p • psi D c r q := by sorry
