-- Prove2me | Theorems.hex_76.hex_b2.Thm_GlobalTheory_UnitaryBC_exists_conj_isAutFormU
-- name    : GlobalTheory.UnitaryBC.exists_conj_isAutFormU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:48:58.311122+00:00
-- url     : https://prove2.me/theorems/76b2986c-f6d9-5dfb-889c-1cbdc7ee7501
-- title:
--   Unitary BC: exists conj is Aut Form U
-- statement:
--   The Unitary BC construction uses the exists conj is Aut Form U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsConjIsAutFormU.lean#L12-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsConjIsAutFormU.lean#L12-L47

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_77.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AutFormDefiniteUnitaryEqSumPolynomialMulAutFormStatement
import Definitions.hex_1b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjPolynomialDefiniteUnitaryRationalStatement
import Definitions.hex_03.hex_66.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DefiniteUnitaryRealApproxAndFiniteInfiniteSplitStatement
import Definitions.hex_c4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDefiniteUnitaryFunctionPolynomialMulSmoothStatement
import Definitions.hex_1a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjIsAutFormU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.UnitaryBC

theorem GlobalTheory.UnitaryBC.exists_conj_isAutFormU (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (σ : ℂ ≃+* ℂ)
    (φ : UA E n → ℂ) (hφ : IsAutFormU φ) :
    ∃ φ' : UA E n → ℂ, IsAutFormU φ' ∧ ∀ g ∈ finU E n, φ' g = σ (φ g) := by sorry
