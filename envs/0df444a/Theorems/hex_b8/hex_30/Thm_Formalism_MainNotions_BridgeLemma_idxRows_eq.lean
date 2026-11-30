-- Prove2me | Theorems.hex_b8.hex_30.Thm_Formalism_MainNotions_BridgeLemma_idxRows_eq
-- name    : Formalism.MainNotions.BridgeLemma.idxRows_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:30:07.099484+00:00
-- url     : https://prove2.me/theorems/b830aa00-9866-5f91-9d03-f72837b515d4
-- title:
--   Bridge Lemma: idx Rows eq
-- statement:
--   The Bridge Lemma construction uses the idx Rows eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SplitsCompletelyIff.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SplitsCompletelyIff.lean#L16-L23

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_c7.hex_e4.Def_Formalism_HermitianCurvature_PrimeToDifferent
import Definitions.hex_b0.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SplitsCompletelyIff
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField IsDedekindDomain

theorem Formalism.MainNotions.BridgeLemma.idxRows_eq (D : D7) (h0 : SplitsE D (D.host.g 0)) (h1 : SplitsE D (D.host.g 1)) :
    LocalBesselAndTopKernel.idxRows D = Formalism.FourierDecayAlt.Sz.rowIdx D.R.k D.R.rS (D.host.g 0 : ℝ) ^ D.R.f *
      Formalism.FourierDecayAlt.Sz.rowIdx D.R.k D.R.rS (D.host.g 1 : ℝ) ^ D.R.f := by sorry
