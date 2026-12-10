-- Prove2me | Theorems.hex_a1.hex_d8.Thm_P2M_GlobalTheory_CovTop_LowCover_rkK_bot__734e43445b2b
-- name    : P2M_GlobalTheory_CovTop_LowCover_rkK_bot__734e43445b2b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T11:32:42.911826+00:00
-- url     : https://prove2.me/theorems/a1d8af8c-eac7-5522-8554-044e6ca3d2e5
-- title:
--   P2 M Global Theory Cov Top Low Cover rk K bot  734e43445b2b: P2 M Global Theory Cov Top Low Cover rk K bot  734e43445b2b
-- statement:
--   The P2 M Global Theory Cov Top Low Cover rk K bot  734e43445b2b construction uses the P2 M Global Theory Cov Top Low Cover rk K bot  734e43445b2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerBoundOfAllEstimates.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerBoundOfAllEstimates.lean#L56-L58

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HtMapLeOfPoints
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHalfRankSub
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundOfAllEstimates
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.LowCover
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y0 : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y0 cX} {Csz : ℝ}

theorem P2M_GlobalTheory_CovTop_LowCover_rkK_bot__734e43445b2b {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] :
    Formalism.HN.rkK (⊥ : Submodule (𝓞 K) V) = 0 := by sorry

alias «GlobalTheory».«CovTop».«LowCover».«rkK_bot'» := P2M_GlobalTheory_CovTop_LowCover_rkK_bot__734e43445b2b
