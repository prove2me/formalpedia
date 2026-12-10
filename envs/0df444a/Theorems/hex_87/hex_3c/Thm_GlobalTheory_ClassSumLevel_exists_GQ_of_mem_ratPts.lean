-- Prove2me | Theorems.hex_87.hex_3c.Thm_GlobalTheory_ClassSumLevel_exists_GQ_of_mem_ratPts
-- name    : GlobalTheory.ClassSumLevel.exists_GQ_of_mem_ratPts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T11:28:09.348957+00:00
-- url     : https://prove2.me/theorems/873c1991-8dae-5682-bcba-447cd2b36ae4
-- title:
--   Class Sum Level: exists GQ of mem rat Pts
-- statement:
--   The Class Sum Level construction uses the exists GQ of mem rat Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralDefiniteQuotientEqClassSum.lean#L206-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralDefiniteQuotientEqClassSum.lean#L206-L217

import Mathlib
import Definitions.hex_a2.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRatDatum
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
import Definitions.hex_7e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFundamentalDomainEqSumDoubleCosetAvg
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_c1.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelADef
import Definitions.hex_67.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqBase
import Definitions.hex_89.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartNonempty
import Definitions.hex_7f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFormsFiniteStabilisers
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_8f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_e4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralDefiniteQuotientEqClassSum
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_53.hex_1e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_reindex
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ClassSumLevel

theorem GlobalTheory.ClassSumLevel.exists_GQ_of_mem_ratPts {D : D7} (V : HSp D) {n : ℕ} (hn : V.rank = n)
    {x : GL (Fin n) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)}
    (hx : x ∈ ratPts (sigD D) (V.gram.reindex (finCongr hn) (finCongr hn)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) :
    ∃ γ ∈ GQ V, finGLHom V hn γ = x := by sorry
