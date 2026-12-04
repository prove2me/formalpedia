-- Prove2me | Theorems.hex_bc.hex_01.Thm_PositivityTheory_NCmp_isCsd_of_sat
-- name    : PositivityTheory.NCmp.isCsd_of_sat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:47.073455+00:00
-- url     : https://prove2.me/theorems/bc01180a-49ab-5f35-ac23-a4afc6d007e3
-- title:
--   NCmp: is Csd of sat
-- statement:
--   The NCmp construction uses the is Csd of sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SatakeConjugation/CsdIff.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SatakeConjugation/CsdIff.lean#L36-L50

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

theorem PositivityTheory.NCmp.isCsd_of_sat (hS : SatFlip) (hT : ThetaTw) (hJS : GlobalTheory.Published.JacquetShalikaRigidity) {a : ℕ} (ha : 1 ≤ a)
    (π : CG L a)
    (h : ∀ᶠ w in Filter.cofinite, ∃ B, π.HasSat w B ∧ π.HasSat (conjSrc (cc L) w) (B.map (·⁻¹))) : π.IsCsd := by sorry
