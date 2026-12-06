-- Prove2me | Theorems.hex_52.hex_06.Thm_GlobalTheory_ColPeriod_exists_std_split
-- name    : GlobalTheory.ColPeriod.exists_std_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:20:15.889376+00:00
-- url     : https://prove2.me/theorems/5206f7a3-e165-54a9-9fbf-c5e6f722052a
-- title:
--   Col Period: exists std split
-- statement:
--   The Col Period construction uses the exists std split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStdSplit.lean#L25-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStdSplit.lean#L25-L46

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

theorem GlobalTheory.ColPeriod.exists_std_split {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST : Finset (HeightOneSpectrum (𝓞 E))}
    (hST : GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit.SplitNonConj ST) {N : Submodule (𝓞 E) (Sp E n)} (hN : IsSdLat N) :
    ∃ γ : UF E n, ∀ P ∈ ST, localization₂ P.asIdeal (gmap γ.1 N) = stdAt E n P ∧
      localization₂ (conjPrime₂ P).asIdeal (gmap γ.1 N) = stdAt E n (conjPrime₂ P) := by sorry
