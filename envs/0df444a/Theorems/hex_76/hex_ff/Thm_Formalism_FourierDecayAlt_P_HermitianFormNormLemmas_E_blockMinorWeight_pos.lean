-- Prove2me | Theorems.hex_76.hex_ff.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_E_blockMinorWeight_pos
-- name    : Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E.blockMinorWeight_pos
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:13:56.476855+00:00
-- url     : https://prove2.me/theorems/76ffad5b-7801-41e2-b6e7-19749c456543
-- title:
--   E: block Minor Weight pos
-- statement:
--   The E construction uses the block Minor Weight pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UnipotentBlockMeasure.lean#L917-L920
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UnipotentBlockMeasure.lean#L917-L920

import Definitions.hex_4b.hex_5e.Def_Formalism_HermitianCurvature_StatementPN
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_e6.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentBlockMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HermitianFormNormLemmas Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.PN
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.PN
open scoped ComplexOrder ComplexConjugate
open Classical

theorem Formalism.FourierDecayAlt.P.HermitianFormNormLemmas.E.blockMinorWeight_pos {E : Type} [Field E] [NumberField E] {r : ℕ} (γ : Pts E r) :
    0 < Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight γ := by sorry
