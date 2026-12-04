-- Prove2me | Theorems.hex_87.hex_46.Thm_P2M_PositivityTheory_RgHe_SM_inv_cancel___892e1bf44254
-- name    : P2M_PositivityTheory_RgHe_SM_inv_cancel___892e1bf44254
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:06:59.749035+00:00
-- url     : https://prove2.me/theorems/87469357-28be-5ce9-9ee1-e7aa463c504c
-- title:
--   P2 M Positivity Theory Rg He SM inv cancel   892e1bf44254: P2 M Positivity Theory Rg He SM inv cancel   892e1bf44254
-- statement:
--   The P2 M Positivity Theory Rg He SM inv cancel   892e1bf44254 construction uses the P2 M Positivity Theory Rg He SM inv cancel   892e1bf44254 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/ContinuousUmInv.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/ContinuousUmInv.lean#L72-L74

import Definitions.hex_7c.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpan
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Definitions.hex_89.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_ContinuousUmInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.SM
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.FourierDecayAlt.P.CapelliAbstractCharacter CompanionTheory.D.DSIC
variable {m : ℕ} {ε : Fin m → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin m) (Fin m) ℂ → (H →L[ℂ] H)} {S : Submodule ℂ H} {E : Fin m → Fin m → Module.End ℂ S}

theorem P2M_PositivityTheory_RgHe_SM_inv_cancel___892e1bf44254 (hU : IsURepOn (UJset ε) σ) (g : UJ ε) (y : H) : σ (um g⁻¹) (σ (um g) y) = y := by sorry

alias «PositivityTheory».«RgHe».«SM».«inv_cancel''» := P2M_PositivityTheory_RgHe_SM_inv_cancel___892e1bf44254
