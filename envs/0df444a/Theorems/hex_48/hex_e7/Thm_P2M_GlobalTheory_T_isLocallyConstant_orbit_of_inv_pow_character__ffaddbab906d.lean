-- Prove2me | Theorems.hex_48.hex_e7.Thm_P2M_GlobalTheory_T_isLocallyConstant_orbit_of_inv_pow_character__ffaddbab906d
-- name    : P2M_GlobalTheory_T_isLocallyConstant_orbit_of_inv_pow_character__ffaddbab906d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:33:38.607392+00:00
-- url     : https://prove2.me/theorems/48e7863a-aaf1-5254-a507-dc7a219938ed
-- title:
--   P2 M Global Theory T is Locally Constant orbit of inv pow character  ffaddbab906d: P2 M Global Theory T is Locally Constant orbit of inv pow character  ffaddbab906d
-- statement:
--   The P2 M Global Theory T is Locally Constant orbit of inv pow character  ffaddbab906d construction uses the P2 M Global Theory T is Locally Constant orbit of inv pow character  ffaddbab906d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLocallyConstantOrbitOfInvPowCharacterStatement.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLocallyConstantOrbitOfInvPowCharacterStatement.lean#L10-L15

import Mathlib
import Definitions.hex_a1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocallyConstantOrbitOfInvPowCharacter
import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_ed.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocallyConstantOrbitOfInvPowCharacterStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isLocallyConstant_orbit_of_inv_pow_character__ffaddbab906d : ∀ {p : ℕ} {O : Type} [CommRing O] {G : Type} [Group G] [TopologicalSpace G] (ε : G →* Oˣ),
    (∀ N : ℕ, IsLocallyConstant (fun g : G => Ideal.Quotient.mk (Ideal.span {(p : O) ^ N}) ((ε g : Oˣ) : O))) →
    ∀ (e : ℕ) {M : Type} [AddCommGroup M] [Module O M] (ρ : Representation O G M),
    (∀ g m, ρ g m = ((((ε g) ^ e)⁻¹ : Oˣ) : O) • m) → ∀ (m : M) (N : ℕ), (p : O) ^ N • m = 0 →
    IsLocallyConstant (fun g => ρ g m) := by sorry

alias «GlobalTheory».«T».«isLocallyConstant_orbit_of_inv_pow_character'» := P2M_GlobalTheory_T_isLocallyConstant_orbit_of_inv_pow_character__ffaddbab906d
