-- Prove2me | Theorems.hex_87.hex_db.Thm_GlobalTheory_LeviScale_cT_fromCols
-- name    : GlobalTheory.LeviScale.cT_fromCols
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:01:41.331145+00:00
-- url     : https://prove2.me/theorems/87db7083-7fbc-5d90-bad6-e4812d4d6c97
-- title:
--   Levi Scale: c T from Cols
-- statement:
--   The Levi Scale construction uses the c T from Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalLeviScalingIsotropicFrame.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalLeviScalingIsotropicFrame.lean#L18-L20

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_18.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalLeviScalingIsotropicFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LeviScale
variable {E : Type} [Field E] [CharZero E] (σ : E →+* E)

theorem GlobalTheory.LeviScale.cT_fromCols {ι α β : Type} (X : Matrix ι α E) (Y : Matrix ι β E) :
    Formalism.UG.cT σ (fromCols X Y) = fromRows (Formalism.UG.cT σ X) (Formalism.UG.cT σ Y) := by sorry
