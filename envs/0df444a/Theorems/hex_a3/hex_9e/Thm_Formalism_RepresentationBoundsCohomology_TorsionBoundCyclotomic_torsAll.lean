-- Prove2me | Theorems.hex_a3.hex_9e.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_torsAll
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.torsAll
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:08:23.656598+00:00
-- url     : https://prove2.me/theorems/a39ed7ef-88c2-5ac2-96e8-56e7fe18f02f
-- title:
--   Torsion Bound Cyclotomic: tors All
-- statement:
--   The Torsion Bound Cyclotomic construction uses the tors All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/CancelRight.lean#L175-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/CancelRight.lean#L175-L201

import Definitions.hex_ae.hex_05.Def_Formalism_WachLatticeTwists_HodgeTateChains_ProductEqXiPowerSmulOne
import Definitions.hex_8d.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbationStatement
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
import Theorems.hex_3b.hex_e1.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_piece

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.torsAll (ℓ : ℕ) [Fact ℓ.Prime] (w : ℤ_[ℓ]ˣ) (m : ℕ) (hm : 1 ≤ m) (h2 : ℓ = 2 → 2 ≤ m)
    (hw : PadicInt.valuation ((w : ℤ_[ℓ]) - 1) = m) (U : Finset ℤ) (a : ℤ) (D : FreeData ℓ)
    (hD : D.Inputs) (hP : ∀ i, (D.piece i).Inputs w U (a + i))
    (hk : ∀ i k j, i < k → k < j → ∀ x, D.i1 i k j x = 0 → ∃ t : ℕ, ((ℓ : ℤ_[ℓ]) ^ t) • x = 0) :
    ∀ n i j, j = i + n + 1 →
      TorsKilled ℓ (D.H1 i j) (∑ x ∈ Finset.Ico i j, (2 + max 1 (rI ℓ m U (a + x)))) := by sorry
