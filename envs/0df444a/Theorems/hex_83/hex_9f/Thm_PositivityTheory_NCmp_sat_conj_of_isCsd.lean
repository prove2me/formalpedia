-- Prove2me | Theorems.hex_83.hex_9f.Thm_PositivityTheory_NCmp_sat_conj_of_isCsd
-- name    : PositivityTheory.NCmp.sat_conj_of_isCsd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:42.092227+00:00
-- url     : https://prove2.me/theorems/839f8dd7-e04f-5182-a8ec-ebf1debb19ad
-- title:
--   NCmp: sat conj of is Csd
-- statement:
--   The NCmp construction uses the sat conj of is Csd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SatakeConjugation/CsdIff.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SatakeConjugation/CsdIff.lean#L29-L34

import Definitions.hex_b8.hex_b6.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CsdDefs
import Definitions.hex_67.hex_84.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CsdIff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open PositivityTheory PositivityTheory.NCmp
open GlobalTheory.CuspRep
variable {L : Type} [Field L] [NumberField L] [IsCMField L]

theorem PositivityTheory.NCmp.sat_conj_of_isCsd (hS : SatFlip) {a : ℕ} (π : CG L a) (h : π.IsCsd) (w : HeightOneSpectrum (𝓞 L))
    (B : Multiset ℂˣ) (hB : π.HasSat w B) : π.HasSat (conjSrc (cc L) w) (B.map (·⁻¹)) := by sorry
