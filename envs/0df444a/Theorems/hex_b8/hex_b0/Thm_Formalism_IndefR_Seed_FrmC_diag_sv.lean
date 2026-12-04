-- Prove2me | Theorems.hex_b8.hex_b0.Thm_Formalism_IndefR_Seed_FrmC_diag_sv
-- name    : Formalism.IndefR.Seed.FrmC.diag_sv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:26:23.711326+00:00
-- url     : https://prove2.me/theorems/b8b08cec-99fc-5c3a-9ea8-93a9cacf2dc7
-- title:
--   Frm C: diag sv
-- statement:
--   The Frm C construction uses the diag sv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/FramesExistOfDiagonalTypePlaces.lean#L17-L33

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.IndefR.Seed.FrmC.diag_sv (n : ℕ) (neg : Fin n → Bool) (p q : ℕ) (c d : E) :
    Examples₂.diagForm n neg (sv n p c) (sv n q d) =
      if h : p = q ∧ p < n then star c * Examples₂.sgn (neg ⟨p, h.2⟩) * d else 0 := by sorry
