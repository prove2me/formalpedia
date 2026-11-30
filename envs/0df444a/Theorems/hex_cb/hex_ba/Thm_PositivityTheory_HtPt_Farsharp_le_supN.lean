-- Prove2me | Theorems.hex_cb.hex_ba.Thm_PositivityTheory_HtPt_Farsharp_le_supN
-- name    : PositivityTheory.HtPt.Farsharp.le_supN
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:14:37.903189+00:00
-- url     : https://prove2.me/theorems/cbbafc7b-c121-5fec-bd0e-3f5b981bd720
-- title:
--   Farsharp: le sup N
-- statement:
--   The Farsharp construction uses the le sup N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FarsharpA.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FarsharpA.lean#L44-L45

import Mathlib
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
import Definitions.hex_bd.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FarsharpA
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
open TensorProduct Coalgebra WithConv GlobalTheory.GroupLikeDerivation
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Farsharp
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
  {O : Type} [CommRing O] [Algebra O C] (hO : ∀ o : O, ‖algebraMap O C o‖ ≤ 1)
  {M : Type} [AddCommGroup M] [Module O M]
include hO

theorem PositivityTheory.HtPt.Farsharp.le_supN [Module.Finite O M] (f : WithConv (M →ₗ[O] C)) (m : M) :
    ‖f.ofConv m‖ ≤ supN f := by sorry
