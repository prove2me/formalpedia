-- Prove2me | Theorems.hex_d9.hex_f7.Thm_P2M_GlobalTheory_BinomRight_prod_monomial__1c012b5c5bc7
-- name    : P2M_GlobalTheory_BinomRight_prod_monomial__1c012b5c5bc7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:23.32154+00:00
-- url     : https://prove2.me/theorems/d9f7449a-9a56-5e31-8ca9-76694c736842
-- title:
--   P2 M Global Theory Binom Right prod monomial  1c012b5c5bc7: P2 M Global Theory Binom Right prod monomial  1c012b5c5bc7
-- statement:
--   The P2 M Global Theory Binom Right prod monomial  1c012b5c5bc7 construction uses the P2 M Global Theory Binom Right prod monomial  1c012b5c5bc7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowSecondAddThirdThreeGroups.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowSecondAddThirdThreeGroups.lean#L12-L19

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ca.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowSecondAddThirdThreeGroups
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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.BinomRight

theorem P2M_GlobalTheory_BinomRight_prod_monomial__1c012b5c5bc7 {R σ ι : Type} [CommRing R] (s : Finset ι) (n : ι → σ →₀ ℕ) (c : ι → R) :
    ∏ i ∈ s, (monomial (n i) (c i) : MvPowerSeries σ R) =
      monomial (∑ i ∈ s, n i) (∏ i ∈ s, c i) := by sorry

alias «GlobalTheory».«BinomRight».«prod_monomial'» := P2M_GlobalTheory_BinomRight_prod_monomial__1c012b5c5bc7
