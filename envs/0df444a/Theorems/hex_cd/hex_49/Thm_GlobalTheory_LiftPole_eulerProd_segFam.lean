-- Prove2me | Theorems.hex_cd.hex_49.Thm_GlobalTheory_LiftPole_eulerProd_segFam
-- name    : GlobalTheory.LiftPole.eulerProd_segFam
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:26:57.600707+00:00
-- url     : https://prove2.me/theorems/cd4920db-be95-4b74-8ac4-c96bc45efe08
-- title:
--   Lift Pole: euler Prod seg Fam
-- statement:
--   The Lift Pole construction uses the euler Prod seg Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyEqOfIsZetaCont.lean#L99-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyEqOfIsZetaCont.lean#L99-L111

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SimplePoleTwistedLift
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_b4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyEqOfIsZetaCont
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LiftPole
open scoped Topology
open NumberField IsDedekindDomain Filter GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift
variable {K : Type} [Field K] [NumberField K] {T : Set (HeightOneSpectrum (𝓞 K))}

theorem GlobalTheory.LiftPole.eulerProd_segFam {t : ℕ} {s : ℂ} (hs : ((t : ℝ) + 1) / 2 < s.re) :
    eulerProd T (segFam 1 t) s = ∏ i ∈ Finset.range t, zetaOff T (s + ((t : ℂ) - 1) / 2 - i) := by sorry
