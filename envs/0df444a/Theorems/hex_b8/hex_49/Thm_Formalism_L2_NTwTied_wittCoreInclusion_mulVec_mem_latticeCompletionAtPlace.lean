-- Prove2me | Theorems.hex_b8.hex_49.Thm_Formalism_L2_NTwTied_wittCoreInclusion_mulVec_mem_latticeCompletionAtPlace
-- name    : Formalism.L2.NTwTied.wittCoreInclusion_mulVec_mem_latticeCompletionAtPlace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:59:33.6376+00:00
-- url     : https://prove2.me/theorems/b849608a-d245-552f-902f-3979fc1e72ad
-- title:
--   NTw Tied: witt Core Inclusion mul Vec mem lattice Completion At Place
-- statement:
--   The NTw Tied construction uses the witt Core Inclusion mul Vec mem lattice Completion At Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/WittCoreInclusionMulVecMemLatticeCompletionAtPla.lean#L262-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/WittCoreInclusionMulVecMemLatticeCompletionAtPla.lean#L262-L274

import Definitions.hex_57.hex_7a.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwDefs
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_52.hex_48.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedGal
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.TwC Polynomial
open scoped TensorProduct NNReal
open Formalism Formalism.L2

theorem Formalism.L2.NTwTied.wittCoreInclusion_mulVec_mem_latticeCompletionAtPlace {D : D7} {F : TwFrame D} (T : NTwTied D F) (i : D.ntw.Tw) (x : ↥D.LL0) :
    F.j0 i x ∈ (F.K0 i).1 := by sorry
