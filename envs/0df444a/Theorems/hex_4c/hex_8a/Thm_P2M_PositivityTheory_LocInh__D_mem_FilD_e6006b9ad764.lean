-- Prove2me | Theorems.hex_4c.hex_8a.Thm_P2M_PositivityTheory_LocInh__D_mem_FilD_e6006b9ad764
-- name    : P2M_PositivityTheory_LocInh__D_mem_FilD_e6006b9ad764
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:26:12.652644+00:00
-- url     : https://prove2.me/theorems/4c8a40ad-929f-59e4-b832-7d0a707cfeae
-- title:
--   P2 M Positivity Theory Loc Inh  D mem Fil D e6006b9ad764: P2 M Positivity Theory Loc Inh  D mem Fil D e6006b9ad764
-- statement:
--   The P2 M Positivity Theory Loc Inh  D mem Fil D e6006b9ad764 construction uses the P2 M Positivity Theory Loc Inh  D mem Fil D e6006b9ad764 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L111-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L111-L114

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open GaloisCommutant
variable {l : ℕ} [Fact l.Prime]

theorem P2M_PositivityTheory_LocInh__D_mem_FilD_e6006b9ad764 (g : GQ l) (a : ℤ) (x : Per6.BdR l) (hx : x ∈ Per6.FilD l a) :
    Per6.σD g x ∈ Per6.FilD l a := by sorry

alias «PositivityTheory».«LocInh».«σD_mem_FilD» := P2M_PositivityTheory_LocInh__D_mem_FilD_e6006b9ad764
