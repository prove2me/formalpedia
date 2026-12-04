-- Prove2me | Theorems.hex_a8.hex_16.Thm_GlobalTheory_PerfectCompl_emb_rat
-- name    : GlobalTheory.PerfectCompl.emb_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:34:57.915706+00:00
-- url     : https://prove2.me/theorems/a816c4a0-28a2-5ed5-b86c-d5540dad9e29
-- title:
--   Perfect Compl: emb rat
-- statement:
--   The Perfect Compl construction uses the emb rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalDualComplementSandwich.lean#L135-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalDualComplementSandwich.lean#L135-L138

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_04.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalDualComplementSandwich
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PerfectCompl
open GlobalTheory.MixModel
variable {D : D7}
variable (V W : HSp D)

theorem GlobalTheory.PerfectCompl.emb_rat {a b : ℕ} (P : Matrix (Fin W.rank) (Fin a) D.host.E) (Q : Matrix (Fin b) (Fin V.rank) D.host.E)
    (γ : Matrix (Fin a) (Fin b) D.host.E) :
    GlobalTheory.IsoMean.emb V W P Q ((incA D).toAddMonoidHom.mapMatrix γ) = ratW W V (P * γ * Q) := by sorry
