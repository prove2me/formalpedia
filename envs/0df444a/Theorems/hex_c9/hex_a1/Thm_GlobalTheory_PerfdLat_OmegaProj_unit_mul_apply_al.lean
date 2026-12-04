-- Prove2me | Theorems.hex_c9.hex_a1.Thm_GlobalTheory_PerfdLat_OmegaProj_unit_mul_apply_al
-- name    : GlobalTheory.PerfdLat.OmegaProj.unit_mul_apply_al
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:28.509078+00:00
-- url     : https://prove2.me/theorems/c9a1f37b-fcbb-5d68-b7e0-d6347dddc494
-- title:
--   Omega Proj: unit mul apply al
-- statement:
--   The Omega Proj construction uses the unit mul apply al property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectoidLatticeSurjectiveProjection.lean#L185-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectoidLatticeSurjectiveProjection.lean#L185-L193

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.OmegaProj
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)

theorem GlobalTheory.PerfdLat.OmegaProj.unit_mul_apply_al (u : (S.R)ˣ) (hb : ∀ m', b D c.dual m' = (u : S.R) • c.dual.alDual (D.toLie G.dual m'))
    (m' : D.Cov G.dual) (x : Fin G.height → S.R) :
    (u : S.R) * (D.toLie G.dual m') (c.al x) = ∑ j, x j * fontaineTheta S.R p (coord D c.dual m' j) := by sorry
