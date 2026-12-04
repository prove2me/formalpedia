-- Prove2me | Theorems.hex_81.hex_3c.Thm_P2M_GlobalTheory_PerfdLat_OmegaProj_exists_smul_dual__169f675638ac
-- name    : P2M_GlobalTheory_PerfdLat_OmegaProj_exists_smul_dual__169f675638ac
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:27.080848+00:00
-- url     : https://prove2.me/theorems/813c01ef-b7b2-5d5b-b3fe-52f687a0c59f
-- title:
--   P2 M Global Theory Perfd Lat Omega Proj exists smul dual  169f675638ac: P2 M Global Theory Perfd Lat Omega Proj exists smul dual  169f675638ac
-- statement:
--   The P2 M Global Theory Perfd Lat Omega Proj exists smul dual  169f675638ac construction uses the P2 M Global Theory Perfd Lat Omega Proj exists smul dual  169f675638ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectoidLatticeSurjectiveProjection.lean#L96-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectoidLatticeSurjectiveProjection.lean#L96-L111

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

theorem P2M_GlobalTheory_PerfdLat_OmegaProj_exists_smul_dual__169f675638ac {B X Y : Type} [CommRing B] [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y]
    {a : B} (ha : IsSMulRegular B a) (F : X →ₗ[B] Module.Dual B Y) (hF : ∀ x y, ∃ r, a * r = F x y) :
    ∃ Ψ : X →ₗ[B] Module.Dual B Y, ∀ x y, a * Ψ x y = F x y := by sorry

alias «GlobalTheory».«PerfdLat».«OmegaProj».«exists_smul_dual₂» := P2M_GlobalTheory_PerfdLat_OmegaProj_exists_smul_dual__169f675638ac
