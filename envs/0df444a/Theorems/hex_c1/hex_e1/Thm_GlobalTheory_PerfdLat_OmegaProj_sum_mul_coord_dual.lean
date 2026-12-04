-- Prove2me | Theorems.hex_c1.hex_e1.Thm_GlobalTheory_PerfdLat_OmegaProj_sum_mul_coord_dual
-- name    : GlobalTheory.PerfdLat.OmegaProj.sum_mul_coord_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:33.49272+00:00
-- url     : https://prove2.me/theorems/c1e19956-0332-5df5-9e09-34f4cae0b0c6
-- title:
--   Omega Proj: sum mul coord dual
-- statement:
--   The Omega Proj construction uses the sum mul coord dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectoidLatticeSurjectiveProjection.lean#L171-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectoidLatticeSurjectiveProjection.lean#L171-L179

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

theorem GlobalTheory.PerfdLat.OmegaProj.sum_mul_coord_dual (k : Fin G.height → Ainf p S.R) (m : D.Cov G) (hk : piMap frobenius _ k = coord D c m)
    (m' : D.Cov G.dual) : ∑ j, k j * coord D c.dual m' j =
      muN S 1 * phiInv p S.R (D.du S G.dual (D.φ S G.dual.dual m') m) := by sorry
