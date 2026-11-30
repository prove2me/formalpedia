-- Prove2me | Theorems.hex_7e.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_exists_sep_f8dcedc1a3b3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_exists_sep_f8dcedc1a3b3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:17:21.27117+00:00
-- url     : https://prove2.me/theorems/7ef93dea-a90e-5b54-a2bc-448c781ee1d7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite exists sep f8dcedc1a3b3: P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite exists sep f8dcedc1a3b3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite exists sep f8dcedc1a3b3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite exists sep f8dcedc1a3b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L488-L535
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L488-L535

import Mathlib
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
import Definitions.hex_ce.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAvoidFormFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_exists_sep_f8dcedc1a3b3 {e : K → ℕ} (he : ∀ k, 1 ≤ e k) {z w : (Σ k, ι k) → ℂ}
    (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) (hw : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0)
    (hn : ¬ ∃ r : K → ℂ, (∀ k, r k ≠ 0) ∧ z = fun p => r p.1 * w p) :
    ∃ Q : MRingOver ℂ ι, IsMultiHomog Q e ∧ eval w Q = 0 ∧ eval z Q ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AvoidFormFinite».«exists_sep» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_exists_sep_f8dcedc1a3b3
