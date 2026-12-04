-- Prove2me | Theorems.hex_a3.hex_b4.Thm_Formalism_L2_NTwTied_emb0b_eq_emb0_conj
-- name    : Formalism.L2.NTwTied.emb0b_eq_emb0_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:59:30.341261+00:00
-- url     : https://prove2.me/theorems/a3b48903-1184-51c4-b594-550f65ac995d
-- title:
--   NTw Tied: emb0b eq emb0 conj
-- statement:
--   The NTw Tied construction uses the emb0b eq emb0 conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/WittCoreInclusionMulVecMemLatticeCompletionAtPla.lean#L109-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/WittCoreInclusionMulVecMemLatticeCompletionAtPla.lean#L109-L113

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

theorem Formalism.L2.NTwTied.emb0b_eq_emb0_conj {D : D7} {F : TwFrame D} (_T : NTwTied D F) (hc : ConjPreservesLL0 D) (i : D.ntw.Tw)
    (x : ↥D.LL0) :
    ∃ y : ↥D.LL0, (y : D.what₂.LL) = star (x : D.what₂.LL) ∧ D.ntw.emb0b i x = D.ntw.emb0 i y := by sorry
