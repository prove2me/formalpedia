-- Prove2me | Theorems.hex_77.hex_78.Thm_P2M_PositivityTheory_SiegelWeilFormula_Avac_q_ht__1941207ee3f7
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Avac_q_ht__1941207ee3f7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:25:05.978364+00:00
-- url     : https://prove2.me/theorems/77780cdd-0fdb-51fb-acee-7ae346e12276
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Avac q ht  1941207ee3f7: P2 M Positivity Theory Siegel Weil Formula Avac q ht  1941207ee3f7
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Avac q ht  1941207ee3f7 construction uses the P2 M Positivity Theory Siegel Weil Formula Avac q ht  1941207ee3f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/VacuumIwasawa/EmEqInr.lean#L180-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/VacuumIwasawa/EmEqInr.lean#L180-L185

import Definitions.hex_e7.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IsParOfFrame
import Definitions.hex_6b.hex_62.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_EmEqInr
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Avac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.Doubling (absE)

theorem P2M_PositivityTheory_SiegelWeilFormula_Avac_q_ht__1941207ee3f7 {d : SD σ} (L : LD d) {q : d.G} {lam : (AE F E)ˣ} (hq : IsQ F E L.i₀ (inFrame d.b q) lam) (h : L.sd.G) :
    d.a (q * L.j h) = (absE F E lam : ℝ) * L.a h := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Avac».«q_ht'» := P2M_PositivityTheory_SiegelWeilFormula_Avac_q_ht__1941207ee3f7
