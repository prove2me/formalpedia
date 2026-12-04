-- Prove2me | Theorems.hex_87.hex_83.Thm_GlobalTheory_PerfdLat_zeta_sub_one_smul_mem_base
-- name    : GlobalTheory.PerfdLat.zeta_sub_one_smul_mem_base
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:38:46.668133+00:00
-- url     : https://prove2.me/theorems/87834581-9971-5b11-ab4d-65f402ef21f5
-- title:
--   Perfd Lat: zeta sub one smul mem base
-- statement:
--   The Perfd Lat construction uses the zeta sub one smul mem base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSubOneSmulMemBase.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSubOneSmulMemBase.lean#L11-L14

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_0e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneSmulMemBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat

theorem GlobalTheory.PerfdLat.zeta_sub_one_smul_mem_base (p : ℕ) [Fact p.Prime] (D : PrismData p) (S : CycPerfd p) (G : PDivGroup p S.R)
    (c : ConstTate (eps S) G) : ∀ n, ∀ x ∈ H D c n, (zeta S.ε (n + 1) - 1) • x ∈ base S G.height := by sorry
