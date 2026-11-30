-- Prove2me | Theorems.hex_6e.hex_43.Thm_Formalism_MainNotions_BridgeLemma_frm_stdLat_isOrtho
-- name    : Formalism.MainNotions.BridgeLemma.frm_stdLat_isOrtho
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:56:43.226868+00:00
-- url     : https://prove2.me/theorems/6e435081-4605-5879-828d-98097d3418d4
-- title:
--   Bridge Lemma: frm std Lat is Ortho
-- statement:
--   The Bridge Lemma construction uses the frm std Lat is Ortho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/LocalFormOfHypotheses.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/LocalFormOfHypotheses.lean#L14-L25

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_f3.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LocalFormOfHypotheses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.BridgeLemma.frm_stdLat_isOrtho (K : Type) [Field K] [NumberField K] [StarRing K] (j : ℕ) :
    Formalism.HermitianLatticesTheory.IsOrthoLattice (Cnt.stdH K j) (stdLat K j) j := by sorry
