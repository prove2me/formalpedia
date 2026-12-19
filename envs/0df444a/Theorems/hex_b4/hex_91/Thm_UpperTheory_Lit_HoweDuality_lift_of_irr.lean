-- Prove2me | Theorems.hex_b4.hex_91.Thm_UpperTheory_Lit_HoweDuality_lift_of_irr
-- name    : UpperTheory.Lit.HoweDuality.lift_of_irr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T08:32:33.12878+00:00
-- url     : https://prove2.me/theorems/b491d28e-6701-51c0-b293-e4c2c071e451
-- title:
--   Howe Duality: lift of irr
-- statement:
--   The Howe Duality construction uses the lift of irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/MingZel.lean#L17-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/MingZel.lean#L17-L44

import Definitions.hex_28.hex_09.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_BridgeTrue
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
import Definitions.hex_1b.hex_4e.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupportSB
import Definitions.hex_ba.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_GermUnique
import Definitions.hex_f7.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_RepInvApply
import Definitions.hex_13.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MemBallMSelf
import Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc
import Definitions.hex_fb.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MeasurableSetBallM
import Definitions.hex_3d.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ExtBasis
import Definitions.hex_0a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityOfMinguez
import Definitions.hex_de.hex_a8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ThetaLiftOfZel
import Definitions.hex_ff.hex_f7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_MingZel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.Published ValuativeRel PositivityTheory.Tls2.Ming3 PositivityTheory.Rg.Ming
open scoped TensorProduct
open UpperTheory UpperTheory.Lit UpperTheory.Lit.HoweDuality

theorem UpperTheory.Lit.HoweDuality.lift_of_irr (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ)
    (μ : kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (GL (Fin r) k) V) (π : Representation ℂ (GL (Fin (r + t)) k) W) (hrt : r < t)
    (hμs : IsSmoothChar μ) (hμu : IsUnitaryChar μ) (hσu : IsUnitarisable σ) (hπs : IsSmooth π) (hπi : π.IsIrreducible)
    (hIi : (prod₂ σ (detRep (Fin t) μ)).IsIrreducible) (hθ : ThetaPair μ σ π) :
    Nonempty (π.Equiv (prod₂ σ (detRep (Fin t) μ))) := by sorry
