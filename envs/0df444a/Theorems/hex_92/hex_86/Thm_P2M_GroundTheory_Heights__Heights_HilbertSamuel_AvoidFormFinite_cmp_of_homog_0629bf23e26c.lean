-- Prove2me | Theorems.hex_92.hex_86.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_cmp_of_homog_0629bf23e26c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_cmp_of_homog_0629bf23e26c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:12:38.173507+00:00
-- url     : https://prove2.me/theorems/928650c3-6461-59f3-92d8-2d4940b870f8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite cmp of homog 0629bf23e26c: P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite cmp of homog 0629bf23e26c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite cmp of homog 0629bf23e26c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Avoid Form Finite cmp of homog 0629bf23e26c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L142-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAvoidFormFinite.lean#L142-L152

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_cmp_of_homog_0629bf23e26c {h : MRingOver ℂ ι} {b : K → ℕ} (hh : IsMultiHomog h b) (D : K → ℕ) :
    cmp D h = if b = D then h else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AvoidFormFinite».«cmp_of_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_cmp_of_homog_0629bf23e26c
