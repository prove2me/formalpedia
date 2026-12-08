-- Prove2me | Theorems.hex_7f.hex_95.Thm_GlobalTheory_CplDead_intAt_of_mem_stdAt
-- name    : GlobalTheory.CplDead.intAt_of_mem_stdAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T04:05:55.852429+00:00
-- url     : https://prove2.me/theorems/7f95674f-d87f-5d63-8dc8-521086b95b32
-- title:
--   Cpl Dead: int At of mem std At
-- statement:
--   The Cpl Dead construction uses the int At of mem std At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/XiCpl1EqZeroOfFrames.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/XiCpl1EqZeroOfFrames.lean#L55-L59

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_c9.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPlaceCouplingIndexFiniteLevelStable
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_15.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FullOfSpanEqTop
import Definitions.hex_4a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_XiCpl1EqZeroOfFrames
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix ValuativeRel Formalism.L2.Col
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CplDead
open Formalism.HermitianLatticesTheory GlobalTheory.ThetaMove
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CplDead.intAt_of_mem_stdAt {n : ℕ} {P : HeightOneSpectrum (𝓞 E)} {x : Sp E n} (hx : x ∈ stdAt E n P) (i : Fin n) :
    IntAt P (x i) := by sorry
