-- Prove2me | Theorems.hex_be.hex_73.Thm_GlobalTheory_PerfectCompl_sum_single_right
-- name    : GlobalTheory.PerfectCompl.sum_single_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:35:41.643351+00:00
-- url     : https://prove2.me/theorems/be73dccd-86ce-5ada-b996-757959dfa08b
-- title:
--   Perfect Compl: sum single right
-- statement:
--   The Perfect Compl construction uses the sum single right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalDualComplementSandwich.lean#L110-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalDualComplementSandwich.lean#L110-L118

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_04.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalDualComplementSandwich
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

theorem GlobalTheory.PerfectCompl.sum_single_right {a b : ℕ} (i : Fin a) (j : Fin b) (u : AE D) (y : Mx D a b) :
    ∑ i', ∑ j', cA D (y i' j') * Matrix.single i j u i' j' = cA D (y i j) * u := by sorry
