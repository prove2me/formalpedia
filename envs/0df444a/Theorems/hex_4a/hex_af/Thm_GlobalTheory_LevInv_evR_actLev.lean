-- Prove2me | Theorems.hex_4a.hex_af.Thm_GlobalTheory_LevInv_evR_actLev
-- name    : GlobalTheory.LevInv.evR_actLev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:53:54.61396+00:00
-- url     : https://prove2.me/theorems/4aafa771-def8-5152-9a8b-32a181a067c5
-- title:
--   Lev Inv: ev R act Lev
-- statement:
--   The Lev Inv construction uses the ev R act Lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreConstantIffCoveringGroupInvariant.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreConstantIffCoveringGroupInvariant.lean#L18-L32

import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverFibreTorsorTrivialLevelChanges
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackExistsUnique
import Definitions.hex_b2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevOfLiftsOfEqOne
import Definitions.hex_3a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreConstantIffCoveringGroupInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
open CategoryTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevInv

theorem GlobalTheory.LevInv.evR_actLev {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
    {Xo : Moduli Dw l} {c : Coeff l} {G : Type} [Group G]
    {lev : G → (Dw.La →ₗ[𝓞 D.host.E] Dw.La) × (Dw.La →ₗ[𝓞 D.host.E] Dw.La)}
    (hL : ActLev (Xo := Xo) c lev) {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ} {g : Rul Xo c} (hg : g ∈ sec Xo c a n)
    (γ : G) {k : Type} [Field k] [IsAlgClosed k] [Algebra c.F k] (y y' : FrPt Xo c k)
    (h : levR (Xo := Xo) (c := c) (lev γ) y y') :
    evR Xo c (actLev c lev γ g) y = evR Xo c g y' := by sorry
