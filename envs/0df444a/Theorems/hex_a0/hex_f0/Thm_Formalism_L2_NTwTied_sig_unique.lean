-- Prove2me | Theorems.hex_a0.hex_f0.Thm_Formalism_L2_NTwTied_sig_unique
-- name    : Formalism.L2.NTwTied.sig_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:59:43.842605+00:00
-- url     : https://prove2.me/theorems/a0f0db1e-57b7-5989-bfbf-9c8105d9546d
-- title:
--   NTw Tied: sig unique
-- statement:
--   The NTw Tied construction uses the sig unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/WittCoreInclusionMulVecMemLatticeCompletionAtPla.lean#L156-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/WittCoreInclusionMulVecMemLatticeCompletionAtPla.lean#L156-L172

import Definitions.hex_57.hex_7a.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwDefs
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_52.hex_48.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedGal
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.L2.NTwTied.sig_unique {D : D7} {F : TwFrame D} (T : NTwTied D F) (i : D.ntw.Tw) (s s' : D.ntw.Sig i)
    (hj : D.ntw.jS i s = D.ntw.jS i s') (hb : D.ntw.side i s = D.ntw.side i s')
    (x : TensorProduct (D.ntw.O i) (FractionRing (D.ntw.O i)) (D.ntw.B i (D.ntw.jS i s) (D.ntw.side i s)))
    (hx : x ≠ 0)
    (h : ∀ k P, P ∉ D.ntw.S0 i →
      ((D.ntw.hk i (D.ntw.jS i s) (D.ntw.side i s) k P).lTensor (FractionRing (D.ntw.O i))) x =
        algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i)) (D.ntw.hEig i s k P) • x ∧
      ((D.ntw.hk i (D.ntw.jS i s) (D.ntw.side i s) k P).lTensor (FractionRing (D.ntw.O i))) x =
        algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i)) (D.ntw.hEig i s' k P) • x) : s = s' := by sorry
