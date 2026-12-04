-- Prove2me | Theorems.hex_c7.hex_2d.Thm_GlobalTheory_ColPeriod_splitNonConj_vG
-- name    : GlobalTheory.ColPeriod.splitNonConj_vG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:20:17.722764+00:00
-- url     : https://prove2.me/theorems/c72d228e-acdc-5bec-bf7a-6ca7e9484795
-- title:
--   Col Period: split Non Conj v G
-- statement:
--   The Col Period construction uses the split Non Conj v G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStdSplit.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStdSplit.lean#L14-L23

import Mathlib
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Definitions.hex_1d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStdSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod
open Formalism.L2.Col Formalism.HermitianLatticesTheory GlobalTheory.StdReps

theorem GlobalTheory.ColPeriod.splitNonConj_vG {X : Fields} {Pr : Primes X} (hPr : Pr.Ok) (i : Fin 2) :
    GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit.SplitNonConj (Pr.vG i) := by sorry
