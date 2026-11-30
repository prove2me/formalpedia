-- Prove2me | Theorems.hex_9a.hex_2f.Thm_GlobalTheory_EtaleHensel_algHom_eq_of_residue_eq
-- name    : GlobalTheory.EtaleHensel.algHom_eq_of_residue_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:58:52.614541+00:00
-- url     : https://prove2.me/theorems/9a2f613c-33a7-49e5-8e39-aaab6ae6ca27
-- title:
--   Etale Hensel: alg Hom eq of residue eq
-- statement:
--   The Etale Hensel construction uses the alg Hom eq of residue eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveResidueCompEtaleHenselian.lean#L11-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveResidueCompEtaleHenselian.lean#L11-L35

import Mathlib
import Definitions.hex_56.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDiscreteValuationRingOfMaximalIdealEqSpa
import Definitions.hex_cc.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RangeLeRangeOfIsUnramifiedAt
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselian
import Theorems.hex_ae.hex_5b.Thm_GlobalTheory_UnramifiedEmbedding_algHom_eq_of_residue_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.EtaleHensel
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

theorem GlobalTheory.EtaleHensel.algHom_eq_of_residue_eq [Algebra.Etale R A] [IsLocalRing B] {φ₁ φ₂ : A →ₐ[R] B}
    (h : ∀ a, residue B (φ₁ a) = residue B (φ₂ a)) : φ₁ = φ₂ := by sorry
