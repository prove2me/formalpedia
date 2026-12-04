-- Prove2me | Theorems.hex_96.hex_07.Thm_Formalism_MainNotions_GappedMultiplicityBounds_thrDS_lt
-- name    : Formalism.MainNotions.GappedMultiplicityBounds.thrDS_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:38:27.358884+00:00
-- url     : https://prove2.me/theorems/9607e44f-326d-51e1-8186-970a1f7e353e
-- title:
--   Gapped Multiplicity Bounds: thr DS lt
-- statement:
--   The Gapped Multiplicity Bounds construction uses the thr DS lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeFamilyOfGappedMultiplicity.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeFamilyOfGappedMultiplicity.lean#L12-L20

import Definitions.hex_64.hex_73.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HCFdegRGap
import Definitions.hex_f9.hex_b8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesExistence_LowKMultOneG
import Definitions.hex_1d.hex_9f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfGappedMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.GappedMultiplicityBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.StandardLattice PI.UnitaryGroupMassFormula.HCFdegRGap

theorem Formalism.MainNotions.GappedMultiplicityBounds.thrDS_lt {N : ℕ} (ε : Fin N → Bool) {h : ℝ}
    (hh : 32 * (N : ℝ) * ((Finset.univ.filter (fun a => ε a = true)).card : ℝ) *
      ((Finset.univ.filter (fun a => ε a = false)).card : ℝ) + 2 < h) :
    Formalism.MainNotions.GapDS.thrDS ε < h := by sorry
