-- Prove2me | Theorems.hex_d7.hex_aa.Thm_GlobalTheory_CovHt_HTLink_recVal_le
-- name    : GlobalTheory.CovHt.HTLink.recVal_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:37:18.19858+00:00
-- url     : https://prove2.me/theorems/d7aa520d-53d4-5f65-a57c-7e04198fec00
-- title:
--   HTLink: rec Val le
-- statement:
--   The HTLink construction uses the rec Val le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightValuationLeRecursive.lean#L19-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightValuationLeRecursive.lean#L19-L73

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_15.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumAbsExponentLeL1Norm
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightValuationLeRecursive
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar
  GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal NNReal
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.HTLink

theorem GlobalTheory.CovHt.HTLink.recVal_le : GlobalTheory.CovHt.HTDiag.DiagBound → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E]
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (p : ℕ)
    (pl : HeightOneSpectrum (𝓞 c.F)), p.Prime → (p : 𝓞 c.F) ∈ pl.asIdeal → ∀ w ∈ (htVals Xo c).1 pl,
    ∃ v ∈ (recVals Xo c).1 pl, ∀ (u : AllWt.Weight Dw), ∀ f ∈ secZ Xo c (exOf Dw u 0),
      v f ≤ w f + (((vLa pl (p : c.F) : ℝ) * htEx E p * l1 u : ℝ) : EReal) := by sorry
