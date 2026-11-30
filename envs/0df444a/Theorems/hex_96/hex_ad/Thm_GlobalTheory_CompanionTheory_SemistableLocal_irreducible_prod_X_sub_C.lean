-- Prove2me | Theorems.hex_96.hex_ad.Thm_GlobalTheory_CompanionTheory_SemistableLocal_irreducible_prod_X_sub_C
-- name    : GlobalTheory.CompanionTheory.SemistableLocal.irreducible_prod_X_sub_C
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:57:43.223799+00:00
-- url     : https://prove2.me/theorems/96adbcb6-a581-4086-8629-233dd5268363
-- title:
--   Semistable Local: irreducible prod X sub C
-- statement:
--   The Semistable Local construction uses the irreducible prod X sub C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemistableModelRingIsDomain.lean#L7-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemistableModelRingIsDomain.lean#L7-L80

import Mathlib
import Definitions.hex_d4.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableModelRingIsDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SemistableLocal
open MvPolynomial

theorem GlobalTheory.CompanionTheory.SemistableLocal.irreducible_prod_X_sub_C (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ) (m' r : ℕ) (hr : 1 ≤ r) :
    Irreducible ((∏ i ∈ Finset.univ.filter (fun i : Fin (m' + 1) => (i : ℕ) < r), X i) - C ϖ :
      MvPolynomial (Fin (m' + 1)) O) := by sorry
