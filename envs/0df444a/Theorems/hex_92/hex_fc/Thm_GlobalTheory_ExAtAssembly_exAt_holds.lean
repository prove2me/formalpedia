-- Prove2me | Theorems.hex_92.hex_fc.Thm_GlobalTheory_ExAtAssembly_exAt_holds
-- name    : GlobalTheory.ExAtAssembly.exAt_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:28:03.865583+00:00
-- url     : https://prove2.me/theorems/92fc1d3e-b4e5-532b-b5bb-e03b134048bc
-- title:
--   Ex At Assembly: ex At holds
-- statement:
--   The Ex At Assembly construction uses the ex At holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntertwinersAndLiftsExistAtChoices.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntertwinersAndLiftsExistAtChoices.lean#L22-L29

import Mathlib
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_10.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInnerStepIntertwinersThetaChainStatement
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLastStepIntertwinerChainStatement
import Definitions.hex_fe.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInnerStepThetaLiftsStatement
import Definitions.hex_d6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLastStepThetaLiftStatement
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExThOfChain
import Definitions.hex_2c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLowestKTypeCoeffSpaceFockMapStatement
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultiplicitySpaceThetaMapOfRapidDecayStatement
import Definitions.hex_7d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaLiftGoodProjectorModelsStatement
import Definitions.hex_a5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinersAndLiftsExistAtChoices
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ExAtAssembly

theorem GlobalTheory.ExAtAssembly.exAt_holds : GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.CasselmanWallach → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → R.IsFam → R.IsModels → R.grp_record → HostHyp D → R.IsChainW → R.IsThPW → R.ExAt := by sorry
