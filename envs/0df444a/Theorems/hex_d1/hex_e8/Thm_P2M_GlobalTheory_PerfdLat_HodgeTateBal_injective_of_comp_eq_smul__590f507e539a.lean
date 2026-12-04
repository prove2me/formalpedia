-- Prove2me | Theorems.hex_d1.hex_e8.Thm_P2M_GlobalTheory_PerfdLat_HodgeTateBal_injective_of_comp_eq_smul__590f507e539a
-- name    : P2M_GlobalTheory_PerfdLat_HodgeTateBal_injective_of_comp_eq_smul__590f507e539a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:16.467903+00:00
-- url     : https://prove2.me/theorems/d1e8499c-9569-5c81-8549-0cfa82a3762f
-- title:
--   P2 M Global Theory Perfd Lat Hodge Tate Bal injective of comp eq smul  590f507e539a: P2 M Global Theory Perfd Lat Hodge Tate Bal injective of comp eq smul  590f507e539a
-- statement:
--   The P2 M Global Theory Perfd Lat Hodge Tate Bal injective of comp eq smul  590f507e539a construction uses the P2 M Global Theory Perfd Lat Hodge Tate Bal injective of comp eq smul  590f507e539a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfCompEqSmul.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfCompEqSmul.lean#L15-L34

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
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
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.HodgeTateBal
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_PerfdLat_HodgeTateBal_injective_of_comp_eq_smul__590f507e539a {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Module.Finite R M] [Module.Flat R M] [Module.Finite R N] [Module.Flat R N]
    (hr : Module.rankAtStalk (R := R) M = Module.rankAtStalk N) (u : N →ₗ[R] M) (w : M →ₗ[R] N) {a : R}
    (ha : IsSMulRegular R a) (h : ∀ x, w (u x) = a • x) : Function.Injective w := by sorry

alias «GlobalTheory».«PerfdLat».«HodgeTateBal».«injective_of_comp_eq_smul'» := P2M_GlobalTheory_PerfdLat_HodgeTateBal_injective_of_comp_eq_smul__590f507e539a
