-- Prove2me | Theorems.hex_5b.hex_89.Thm_PositivityTheory_HtPt_Rd_chain_le
-- name    : PositivityTheory.HtPt.Rd.chain_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:18:23.721155+00:00
-- url     : https://prove2.me/theorems/5b89cfe1-a862-5a9c-97c0-15ce37d32604
-- title:
--   Rd: chain le
-- statement:
--   The Rd construction uses the chain le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RdChain.lean#L104-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RdChain.lean#L104-L140

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_aa.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdBase
import Definitions.hex_f2.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterExistsStatement
import Definitions.hex_c6.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupRestrictionStatement
import Definitions.hex_b6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupTranslationStatement
import Definitions.hex_83.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderFundamentalIdealStatement
import Definitions.hex_c4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupCharactersStatement
import Definitions.hex_65.hex_8b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdChain
import Theorems.hex_1d.hex_24.Thm_GlobalTheory_CompanionTheory_Relay_stable_hopf_order_fundamental_ideal
import Theorems.hex_f3.hex_da.Thm_GlobalTheory_CompanionTheory_Relay_stable_hopf_order_subgroup_characters
import Theorems.hex_8f.hex_02.Thm_GlobalTheory_T_stable_hopf_order_fundamental_ideal
import Theorems.hex_33.hex_43.Thm_GlobalTheory_T_stable_hopf_order_subgroup_characters
import Theorems.hex_e6.hex_f5.Thm_GlobalTheory_T_stable_hopf_order_subgroup_restriction
import Theorems.hex_98.hex_48.Thm_GlobalTheory_T_teichmuller_character_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rd
variable (hex : type_of% @GlobalTheory.T.teichmuller_character_exists) (hsq : type_of% @GlobalTheory.T.stable_hopf_order_subgroup_restriction)
  (hsplit : type_of% @GlobalTheory.T.stable_hopf_order_fundamental_ideal) (hos : type_of% @GlobalTheory.T.stable_hopf_order_subgroup_characters)
  (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
  (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C] (hv : v.Integers R)
  (hp : v (p : C) < 1) (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ)
  (hF : Fintype.card F = p ^ f)
include hex hsq hsplit hos hv hp hF

theorem PositivityTheory.HtPt.Rd.chain_le (χ : MulChar F R) (n : ℕ) : ∀ (N : Type) [AddCommGroup N] [Module F N] [Fintype N]
    [DecidableEq N] (AA : HopfOrder (C := C) R N), FStable F AA.carrier →
    ∀ (K : ℕ → Submodule F N) (t : ℕ → N), IsChain n K t → ∀ (s : ℕ → NNReal) (r : NNReal),
    (∀ i < n, HasLen v R (OmType (stepOrder AA.carrier (K i) (t i)) χ) (s i)) →
    HasLen v R (OmType AA.carrier χ) r → ∏ i ∈ Finset.range n, s i ≤ r := by sorry
