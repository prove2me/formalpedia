-- Prove2me | Theorems.hex_9d.hex_bc.Thm_GlobalTheory_PerfdLat_CycElem_zeta_sub_one_mem_jacobson
-- name    : GlobalTheory.PerfdLat.CycElem.zeta_sub_one_mem_jacobson
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:56:37.717656+00:00
-- url     : https://prove2.me/theorems/9dbce1b7-1adf-5967-bd34-30b8eff900fa
-- title:
--   Cyc Elem: zeta sub one mem jacobson
-- statement:
--   The Cyc Elem construction uses the zeta sub one mem jacobson property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSubOneMemJacobson.lean#L51-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSubOneMemJacobson.lean#L51-L60

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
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
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.CycElem
variable {p : ℕ} [Fact p.Prime] (S : CycPerfd p)

theorem GlobalTheory.PerfdLat.CycElem.zeta_sub_one_mem_jacobson (k : ℕ) : zeta S.ε k - 1 ∈ (⊥ : Ideal S.R).jacobson := by sorry
