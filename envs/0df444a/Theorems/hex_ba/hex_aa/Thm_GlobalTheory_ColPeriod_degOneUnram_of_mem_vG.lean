-- Prove2me | Theorems.hex_ba.hex_aa.Thm_GlobalTheory_ColPeriod_degOneUnram_of_mem_vG
-- name    : GlobalTheory.ColPeriod.degOneUnram_of_mem_vG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:19:50.231621+00:00
-- url     : https://prove2.me/theorems/baaac226-1ba2-5898-9cd4-22c113b37b61
-- title:
--   Col Period: deg One Unram of mem v G
-- statement:
--   The Col Period construction uses the deg One Unram of mem v G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsNormEqOfSplitFactor.lean#L83-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsNormEqOfSplitFactor.lean#L83-L96

import Mathlib
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_f6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSpanInvol
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ColPeriod
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)

theorem GlobalTheory.ColPeriod.degOneUnram_of_mem_vG {X : Fields} {Pr : Primes X} (hX : X.Ok) (hPr : Pr.Ok) (i : Fin 2)
    {P : HeightOneSpectrum (𝓞 X.E)} (hP : P ∈ Pr.vG i) : DegOneUnram P := by sorry
