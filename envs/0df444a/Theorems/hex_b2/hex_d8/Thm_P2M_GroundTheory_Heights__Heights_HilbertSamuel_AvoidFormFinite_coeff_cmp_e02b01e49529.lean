-- Prove2me | Theorems.hex_b2.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_coeff_cmp_e02b01e49529
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_coeff_cmp_e02b01e49529
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:25:01.039242+00:00
-- url     : https://prove2.me/theorems/b2d846ab-4892-5fe5-a47f-e1d2488eabb6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite coeff cmp e02b01e49529: P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite coeff cmp e02b01e49529
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite coeff cmp e02b01e49529 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite coeff cmp e02b01e49529 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L130-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L130-L133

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_coeff_cmp_e02b01e49529 (D : K → ℕ) (p : MRingOver ℂ ι) (m : (Σ k, ι k) →₀ ℕ) :
    coeff m (cmp D p) = if bdeg m = D then coeff m p else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AvoidFormFinite».«coeff_cmp» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_coeff_cmp_e02b01e49529
