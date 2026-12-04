-- Prove2me | Theorems.hex_ac.hex_ee.Thm_GlobalTheory_CompanionTheory_SiegLoc_NuIndex_relIndex_eq_card_range
-- name    : GlobalTheory.CompanionTheory.SiegLoc.NuIndex.relIndex_eq_card_range
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:12:01.147754+00:00
-- url     : https://prove2.me/theorems/acee52e1-7da3-53c7-9d94-28a10ef2d544
-- title:
--   Nu Index: rel Index eq card range
-- statement:
--   The Nu Index construction uses the rel Index eq card range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityLevelFormula.lean#L40-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityLevelFormula.lean#L40-L69

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_f3.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityLevelFormula
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegLoc GlobalTheory.CompanionTheory.SiegLoc.NuIndex
open MeasureTheory
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [MeasurableSpace V] [BorelSpace V]

theorem GlobalTheory.CompanionTheory.SiegLoc.NuIndex.relIndex_eq_card_range {W P Q : Type} [AddCommGroup W] [AddCommGroup P] [AddCommGroup Q] (L N : AddSubgroup W)
    (f : P →+ W) (g : P →+ Q) (hN : N = L ⊔ f.range) (hfg : ∀ p, g p = 0 ↔ f p ∈ L) :
    L.relIndex N = Nat.card (Set.range g) := by sorry
