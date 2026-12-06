-- Prove2me | Theorems.hex_52.hex_75.Thm_PositivityTheory_Rg_Sw_Glob_DA_mat_inj
-- name    : PositivityTheory.Rg.Sw.Glob.DA.mat_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:14:07.441222+00:00
-- url     : https://prove2.me/theorems/52757a7b-7f38-5fcc-92ac-01fb285ec77d
-- title:
--   DA: mat inj
-- statement:
--   The DA construction uses the mat inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DecompAwayA.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DecompAwayA.lean#L25-L27

import Definitions.hex_22.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Decomp
import Definitions.hex_71.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussLaw
import Definitions.hex_5d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnipotentAtTauMemStabilizer
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_9a.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DecompAwayA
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

theorem PositivityTheory.Rg.Sw.Glob.DA.mat_inj {g h : G D n} (e : mat g = mat h) : g = h := by sorry
