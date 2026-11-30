-- Prove2me | Theorems.hex_86.hex_9f.Thm_LateralTheory_CohomologicalPurity_TubeCut_SumCut_ChainsSumPf_presAFM
-- name    : LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf.presAFM
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:43:22.758203+00:00
-- url     : https://prove2.me/theorems/869fe28a-d7ba-5b78-8074-9ae03b4767ea
-- title:
--   Chains Sum Pf: pres AFM
-- statement:
--   The Chains Sum Pf construction uses the pres AFM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChainsSumPf.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChainsSumPf.lean#L35-L42

import Definitions.hex_1e.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSumPf
import Definitions.hex_b5.hex_2c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChainsSumPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.SumCut LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

theorem LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf.presAFM {C : Type*} [Category* C] [Preadditive C] (J : Type*) [Category* J] [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (AlgebraicTopology.alternatingFaceMapComplex C) := by sorry
