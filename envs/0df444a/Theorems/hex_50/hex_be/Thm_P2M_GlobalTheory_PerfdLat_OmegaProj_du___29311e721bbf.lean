-- Prove2me | Theorems.hex_50.hex_be.Thm_P2M_GlobalTheory_PerfdLat_OmegaProj_du___29311e721bbf
-- name    : P2M_GlobalTheory_PerfdLat_OmegaProj_du___29311e721bbf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:23.056491+00:00
-- url     : https://prove2.me/theorems/50beb57d-869f-52bb-8818-ec9feecbe23a
-- title:
--   P2 M Global Theory Perfd Lat Omega Proj du   29311e721bbf: P2 M Global Theory Perfd Lat Omega Proj du   29311e721bbf
-- statement:
--   The P2 M Global Theory Perfd Lat Omega Proj du   29311e721bbf construction uses the P2 M Global Theory Perfd Lat Omega Proj du   29311e721bbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectoidLatticeSurjectiveProjection.lean#L155-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectoidLatticeSurjectiveProjection.lean#L155-L163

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
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)

theorem P2M_GlobalTheory_PerfdLat_OmegaProj_du___29311e721bbf (c : ConstTate (eps S) G) (m : D.Cov G) (x : D.Cov G.dual) :
    D.du S G.dual (D.φ S G.dual.dual x) (D.φ S G.dual m) = frobenius (xi S.ε) * frobenius (D.du S G.dual x m) := by sorry

alias «GlobalTheory».«PerfdLat».«OmegaProj».«du_φ» := P2M_GlobalTheory_PerfdLat_OmegaProj_du___29311e721bbf
