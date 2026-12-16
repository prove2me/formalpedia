-- Prove2me | Theorems.hex_86.hex_14.Thm_GlobalTheory_TwV_Model_adLawAt_of_clauses
-- name    : GlobalTheory.TwV.Model.adLawAt_of_clauses
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T17:15:04.992976+00:00
-- url     : https://prove2.me/theorems/8614b2ed-78c1-5bac-a451-271fe6d3074f
-- title:
--   Model: ad Law At of clauses
-- statement:
--   The Model construction uses the ad Law At of clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ChartBaseRepresentativePenultimateStep.lean#L203-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ChartBaseRepresentativePenultimateStep.lean#L203-L240

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_f0.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChartBaseRepresentativePenultimateStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Model
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl Kc Y cX} {t : KerEntTied ex} {u : D.what₂.Word} {μ : D.what₂.Tup} {St : ChainCharts D u μ}
  {A : AdData t u μ St} {dtU : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm →* D.Dt} {a : 𝓞 D.host.E}

theorem GlobalTheory.TwV.Model.adLawAt_of_clauses (Hp : AdPins A dtU) (H : AdTie A dtU a) (hE : PtEx A a) (hA : ∀ i hi, PtAway A a i hi) (hL : ∀ i hi, LevAt A dtU a i hi)
    (hR : RatLaw A a) (hS : SizeLaw A a) (hM : MuLaw t u μ dtU)
    (hI : ∀ i hi β β' x x' z, IntOff (t.O u μ).S (xiAd A a i hi β β' x x' z)) :
    AdLawAt A dtU a (xiAd A a) (muOf t u μ dtU) := by sorry
