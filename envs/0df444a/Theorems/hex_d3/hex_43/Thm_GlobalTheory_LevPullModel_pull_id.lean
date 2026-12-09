-- Prove2me | Theorems.hex_d3.hex_43.Thm_GlobalTheory_LevPullModel_pull_id
-- name    : GlobalTheory.LevPullModel.pull_id
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:49:00.733833+00:00
-- url     : https://prove2.me/theorems/d34341b8-d196-558f-b24a-70aaba8ac1a2
-- title:
--   Lev Pull Model: pull id
-- statement:
--   The Lev Pull Model construction uses the pull id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPullOfMoveInv.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPullOfMoveInv.lean#L52-L62

import Mathlib
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_01.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecOfMoveInv
import Definitions.hex_ab.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegers
import Definitions.hex_9f.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPullOfMoveInv
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_2d.hex_bc.Thm_GlobalTheory_EffCartierData_pull_id
import Theorems.hex_06.hex_c5.Thm_GlobalTheory_SecAff_pull_id
import Theorems.hex_de.hex_fd.Thm_GlobalTheory_SecLimit_pull_id
import Theorems.hex_74.hex_24.Thm_GlobalTheory_SheafPull_pull_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevPullModel
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LevPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.LevPullModel.pull_id (nab : NabV Xo c) {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f : Rul Xo c} (hf : f ∈ sec Xo c a n) :
    Pull (GlobalTheory.RawSpan.idCover nab 0) f f := by sorry
