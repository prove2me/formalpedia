-- Prove2me | Theorems.hex_6c.hex_49.Thm_GlobalTheory_ThK_Dbl_stdEx_of
-- name    : GlobalTheory.ThK.Dbl.stdEx_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:41:00.214525+00:00
-- url     : https://prove2.me/theorems/6c493ebb-c57a-5194-9bd4-b9cf4521fee3
-- title:
--   Dbl: std Ex of
-- statement:
--   The Dbl construction uses the std Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/StdExOf.lean#L19-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/StdExOf.lean#L19-L34

import Mathlib
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_11.hex_34.Def_Development_WeilBound_ThetaLifts_LatticeBasics_StdExOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}

theorem GlobalTheory.ThK.Dbl.stdEx_of (h1 : FrameConj) (h2 : HgtEx) : StdEx := by sorry
