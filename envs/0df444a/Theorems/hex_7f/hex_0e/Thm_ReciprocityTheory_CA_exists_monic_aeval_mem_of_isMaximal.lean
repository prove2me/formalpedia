-- Prove2me | Theorems.hex_7f.hex_0e.Thm_ReciprocityTheory_CA_exists_monic_aeval_mem_of_isMaximal
-- name    : ReciprocityTheory.CA.exists_monic_aeval_mem_of_isMaximal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T09:38:30.741962+00:00
-- url     : https://prove2.me/theorems/7f0e9b02-2af3-4a76-971a-97118b45bd65
-- title:
--   CA: exists monic aeval mem of is Maximal
-- statement:
--   The CA construction uses the exists monic aeval mem of is Maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/CommutativeAlgebra/PolynomialHeights/PolyMax.lean#L58-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/CommutativeAlgebra/PolynomialHeights/PolyMax.lean#L58-L71

import Definitions.hex_4f.hex_7e.Def_ReciprocityTheory_CommutativeAlgebra_ChainConnInDim
import Definitions.hex_b0.hex_40.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_PolyMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.CA
open Polynomial IsLocalRing
variable {P : Type*} [CommRing P] [IsLocalRing P]

theorem ReciprocityTheory.CA.exists_monic_aeval_mem_of_isMaximal {S : Type*} [CommRing S] [Algebra P S]
    [Algebra.FiniteType P S] (𝔑 : Ideal S) [𝔑.IsMaximal]
    (h : 𝔑.comap (algebraMap P S) = maximalIdeal P) (x : S) :
    ∃ g : P[X], g.Monic ∧ aeval x g ∈ 𝔑 := by sorry
