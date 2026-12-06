-- Prove2me | Theorems.hex_d4.hex_14.Thm_PositivityTheory_Rg_Sw_Glob_DA_compAt_mul
-- name    : PositivityTheory.Rg.Sw.Glob.DA.compAt_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:13:59.684359+00:00
-- url     : https://prove2.me/theorems/d4142e55-1eba-5061-b6f9-1ae047620983
-- title:
--   DA: comp At mul
-- statement:
--   The DA construction uses the comp At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DecompAwayA.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DecompAwayA.lean#L29-L31

import Definitions.hex_22.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Decomp
import Definitions.hex_71.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussLaw
import Definitions.hex_5d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnipotentAtTauMemStabilizer
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_9a.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DecompAwayA
import Theorems.hex_14.hex_10.Thm_GlobalTheory_OrientedHeis_compAt_mul
import Theorems.hex_41.hex_0b.Thm_GlobalTheory_WeilVacMove_compAt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DA
variable {D : D7} {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DA.compAt_mul (θ : InfFam D) (τ : D.what₂.Tau) {k : ℕ} (A B : Mx D k k) :
    compAt θ τ (A * B) = compAt θ τ A * compAt θ τ B := by sorry
