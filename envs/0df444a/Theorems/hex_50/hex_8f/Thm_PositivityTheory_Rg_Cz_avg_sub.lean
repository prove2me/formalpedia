-- Prove2me | Theorems.hex_50.hex_8f.Thm_PositivityTheory_Rg_Cz_avg_sub
-- name    : PositivityTheory.Rg.Cz.avg_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:12:33.44914+00:00
-- url     : https://prove2.me/theorems/508ffb4a-d56a-5363-a74e-8f85b71d1f10
-- title:
--   Cz: avg sub
-- statement:
--   The Cz construction uses the avg sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/ArchimedeanWhittakerDerivatives/AvgIntegralSwap.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/ArchimedeanWhittakerDerivatives/AvgIntegralSwap.lean#L14-L16

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_06.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageAddOfPeriodic
import Definitions.hex_b1.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgSubOfPer
import Definitions.hex_ea.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgIntervalIntegralSwap
import Definitions.hex_6f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_AvgIntegralSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
open GlobalTheory.CuspGeneric MeasureTheory
variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G]

theorem PositivityTheory.Rg.Cz.avg_sub (Γ : AddSubgroup G) (hΓ : IsCoLat Γ) (Φ Φ' : G → ℂ) (h : Per Γ Φ) (h' : Per Γ Φ') :
    avg Γ (fun x => Φ x - Φ' x) = avg Γ Φ - avg Γ Φ' := by sorry
