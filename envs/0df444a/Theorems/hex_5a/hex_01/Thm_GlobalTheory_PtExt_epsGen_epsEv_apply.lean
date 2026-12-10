-- Prove2me | Theorems.hex_5a.hex_01.Thm_GlobalTheory_PtExt_epsGen_epsEv_apply
-- name    : GlobalTheory.PtExt.epsGen_epsEv_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T11:19:00.548729+00:00
-- url     : https://prove2.me/theorems/5a017041-4dea-54f2-a48c-16e1b478037c
-- title:
--   Pt Ext: eps Gen eps Ev apply
-- statement:
--   The Pt Ext construction uses the eps Gen eps Ev apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPointwiseGeneratorOfDualNumberLineBundleGe.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPointwiseGeneratorOfDualNumberLineBundleGe.lean#L18-L20

import Definitions.hex_82.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PtAlgSpOver
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberPointPreimageTopOfReduction
import Definitions.hex_f8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointwiseGeneratorOfDualNumberLineBundleGe
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PtExt
variable {R : Type} [CommRing R]

theorem GlobalTheory.PtExt.epsGen_epsEv_apply {E : Type} [CommRing E] [Algebra R E] (e : Pt (epsR R) E) (u : DualNumber E) :
    epsEv e u = u.fst + u.snd * ptAlg (D := DualNumber R) e DualNumber.eps := by sorry
