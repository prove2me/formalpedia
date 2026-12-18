-- Prove2me | Theorems.hex_9e.hex_84.Thm_GlobalTheory_Dieu_EtFromConn_addHom_eq_of_basis
-- name    : GlobalTheory.Dieu.EtFromConn.addHom_eq_of_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T02:32:14.464153+00:00
-- url     : https://prove2.me/theorems/9e841bbf-b31d-518e-a2da-6d7efd4785f0
-- title:
--   Et From Conn: add Hom eq of basis
-- statement:
--   The Et From Conn construction uses the add Hom eq of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleDieudonneTransposeComp.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleDieudonneTransposeComp.lean#L15-L24

import Mathlib
import Definitions.hex_6e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRedDual
import Definitions.hex_c6.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupBaseChangeIsConnIsEtPerfect
import Definitions.hex_75.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneBaseChangeBasisStatement
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_6f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDieudonneTransposeComp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.Dieu.EtFromConn
open GlobalTheory GlobalTheory.Dieu GlobalTheory.Dieu.EtFromConn

theorem GlobalTheory.Dieu.EtFromConn.addHom_eq_of_basis {R S M ι : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) (ρ : R →+* S) (F₁ F₂ : M →+ S)
    (h₁ : ∀ (c : R) x, F₁ (c • x) = ρ c * F₁ x) (h₂ : ∀ (c : R) x, F₂ (c • x) = ρ c * F₂ x)
    (h : ∀ i, F₁ (b i) = F₂ (b i)) (x : M) : F₁ x = F₂ x := by sorry
