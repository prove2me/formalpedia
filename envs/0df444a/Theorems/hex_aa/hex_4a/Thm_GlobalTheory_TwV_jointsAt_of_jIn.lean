-- Prove2me | Theorems.hex_aa.hex_4a.Thm_GlobalTheory_TwV_jointsAt_of_jIn
-- name    : GlobalTheory.TwV.jointsAt_of_jIn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:07:27.224185+00:00
-- url     : https://prove2.me/theorems/aa4afc0b-4fce-55ba-a8c0-37073572f4cd
-- title:
--   Tw V: joints At of j In
-- statement:
--   The Tw V construction uses the joints At of j In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JointsAtSplitUnramifiedPlacesOfChainCharts.lean#L26-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JointsAtSplitUnramifiedPlacesOfChainCharts.lean#L26-L75

import Mathlib
import Definitions.hex_83.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingYAlt
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_48.hex_72.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_GramLevelZeroEqReindex
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_03.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnifPow
import Definitions.hex_c8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormsSharpAtOfValTied
import Definitions.hex_9c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplAlgLocAt
import Definitions.hex_72.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChTwDGamDvdMemDGam
import Definitions.hex_9e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoprimeAbsNormCcKOfGIdx
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsComparisonSiteDataOverChainChartsStatement
import Definitions.hex_09.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComparisonDataStatementsAtSiteStatement
import Definitions.hex_68.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroLevelStatementsOfJointStatement
import Definitions.hex_e4.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteLabelsWithStepZeroClassMapStatement
import Definitions.hex_f2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComparisonSiteChartsTwistsEqTupleChainStatement
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteLocalIdentificationsEqStepZeroStatement
import Definitions.hex_b5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepBasisSpansLatticeFirstFactorAtPStatement
import Definitions.hex_e5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointsAtSplitUnramifiedPlacesOfChainCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.AgreeLv Formalism.MainNotions.G.KAat Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.Port
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV
set_option maxHeartbeats 4000000

theorem GlobalTheory.TwV.jointsAt_of_jIn : ∀ {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Dx : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Dx cX} (t : KerEntTied ex) (μ : D.what₂.Tup), G.LatTied hT Gi Gl → (∀ u, Nonempty (JIn t u μ)) → GlobalTheory.TwV.JointsAt t μ := by sorry
