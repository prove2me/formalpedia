-- Prove2me | Theorems.hex_9c.hex_09.Thm_Formalism_FourierDecayAlt_P_PBN_cutWord_plusW
-- name    : Formalism.FourierDecayAlt.P.PBN.cutWord_plusW
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:53:29.961128+00:00
-- url     : https://prove2.me/theorems/9c09d9de-fb59-5e39-a43e-c0bdd4c4f4ce
-- title:
--   PBN: cut Word plus W
-- statement:
--   The PBN construction uses the cut Word plus W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GaugeNormPower.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GaugeNormPower.lean#L45-L48

import Definitions.hex_5b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellAction
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_14.hex_ae.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaugeNormPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBN
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R

theorem Formalism.FourierDecayAlt.P.PBN.cutWord_plusW {P : M.Par} {l0 : ℕ} {w : List C.Letter} :
    ∀ ys : List ℝ, KB.CutWord P l0 (KB.plusW ys w) → KB.CutWord P l0 w
  := by sorry
