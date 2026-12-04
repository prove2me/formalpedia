-- Prove2me | Theorems.hex_50.hex_39.Thm_Formalism_L2_NTwTied_mem_range_iff
-- name    : Formalism.L2.NTwTied.mem_range_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:01:51.272264+00:00
-- url     : https://prove2.me/theorems/5039ade7-45b5-57e5-80ff-331f426080b1
-- title:
--   NTw Tied: mem range iff
-- statement:
--   The NTw Tied construction uses the mem range iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/WittCoreInclusionMulVecMemLatticeCompletionAtPla.lean#L220-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/WittCoreInclusionMulVecMemLatticeCompletionAtPla.lean#L220-L231

import Definitions.hex_57.hex_7a.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwDefs
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_52.hex_48.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedGal
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem Formalism.L2.NTwTied.mem_range_iff {D : D7} {F : TwFrame D} (T : NTwTied D F) (i : D.ntw.Tw) (j : ℕ) (b : Bool)
    (f : D.nexp.Fm i j b) :
    f ∈ LinearMap.range (D.nexp.embB i j b) ↔
      f ∈ D.nexp.Bsup i j b ∧ f ∈ NForms.Fm0 D i j b ∧ NForms.eG D i j b f = f := by sorry
