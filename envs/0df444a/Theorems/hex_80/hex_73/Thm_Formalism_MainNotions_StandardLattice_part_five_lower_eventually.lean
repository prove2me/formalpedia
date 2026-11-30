-- Prove2me | Theorems.hex_80.hex_73.Thm_Formalism_MainNotions_StandardLattice_part_five_lower_eventually
-- name    : Formalism.MainNotions.StandardLattice.part_five_lower_eventually
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:22:29.184293+00:00
-- url     : https://prove2.me/theorems/80730085-9fed-409f-8259-1d5c30ae6453
-- title:
--   Standard Lattice: part five lower eventually
-- statement:
--   The Standard Lattice construction uses the part five lower eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LogWeightMinusLogBBound.lean#L362-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LogWeightMinusLogBBound.lean#L362-L400

import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Definitions.hex_3e.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogWeightMinusLogBBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset

theorem Formalism.MainNotions.StandardLattice.part_five_lower_eventually (eps C0 CY : ℝ) (heps : 0 < eps) :
    ∃ x0 : ℝ, ∀ (D : D7) (sc : Scale), sc.eps = eps → x0 ≤ sc.x → MassRatio₂ D → VolumeEqMass₂ D → SigmaDegreeTwoSidedBoundOfGap D →
      PartFourSectionBData D sc 8192 C0 → ∀ (Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ), DataA D sc C0 CY Δ w → ∀ u : D.what₂.Word,
        lowS D sc w ≤ logXuD D u := by sorry
