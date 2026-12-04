-- Prove2me | Theorems.hex_9e.hex_78.Thm_GlobalTheory_DoublingSeries_exists_isZonal_zonalInt
-- name    : GlobalTheory.DoublingSeries.exists_isZonal_zonalInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:41:30.617476+00:00
-- url     : https://prove2.me/theorems/9e789640-759a-5ffb-ba24-9322002feeaa
-- title:
--   Doubling Series: exists is Zonal zonal Int
-- statement:
--   The Doubling Series construction uses the exists is Zonal zonal Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnramifiedDoublingSumGLConvergentLValue.lean#L103-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnramifiedDoublingSumGLConvergentLValue.lean#L103-L164

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_14.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatFunDifferentiableOn
import Definitions.hex_f4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLeCard
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_5e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SummableNonnegFamilyOfDifferentiableOn
import Definitions.hex_a1.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumOfDominatedOfEqNearZero
import Definitions.hex_c0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedDoublingSumGLConvergentLValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.DoublingSeries
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}

theorem GlobalTheory.DoublingSeries.exists_isZonal_zonalInt [MeasurableSpace (GL (Fin N) k)] [BorelSpace (GL (Fin N) k)]
    (μK : Measure (GL (Fin N) k)) [μK.IsHaarMeasure] (hμ : μK (KO k (Fin N)) = 1) (α : Fin N → ℂˣ)
    (ψ : GL (Fin N) k → ℂ) (hψ : IsBorelSph k (borelParam (resCard k) α) ψ) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (π : Representation ℂ (GL (Fin N) k) V),
      HasSatake π α ∧ GlobalTheory.SmGL.IsZonal π (KO k (Fin N)) (zonalInt μK ψ) := by sorry
