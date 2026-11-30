-- Prove2me | Theorems.hex_5f.hex_03.Thm_GlobalTheory_T_bijective_residue_comp_etale_henselian
-- name    : GlobalTheory.T.bijective_residue_comp_etale_henselian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:16:13.927801+00:00
-- url     : https://prove2.me/theorems/5f0314e3-8028-4c07-9308-79ff1b5fc5bd
-- title:
--   T: bijective residue comp etale henselian
-- statement:
--   The T construction uses the bijective residue comp etale henselian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveResidueCompEtaleHenselianStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveResidueCompEtaleHenselianStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselian
import Mathlib
import Definitions.hex_e1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bijective_residue_comp_etale_henselian : ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra.Etale R A] [HenselianLocalRing B], Function.Bijective (fun φ : A →ₐ[R] B => (IsScalarTower.toAlgHom R B (ResidueField B)).comp φ) := by sorry
