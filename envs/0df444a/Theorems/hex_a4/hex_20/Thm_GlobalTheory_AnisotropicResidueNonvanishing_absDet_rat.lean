-- Prove2me | Theorems.hex_a4.hex_20.Thm_GlobalTheory_AnisotropicResidueNonvanishing_absDet_rat
-- name    : GlobalTheory.AnisotropicResidueNonvanishing.absDet_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T18:47:10.612096+00:00
-- url     : https://prove2.me/theorems/a420bc0b-25ff-522f-aed2-9dcdd5553655
-- title:
--   Anisotropic Residue Nonvanishing: abs Det rat
-- statement:
--   The Anisotropic Residue Nonvanishing construction uses the abs Det rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AnisotropicRankZero/WittSphericalSectionLeftInvariantRationalParabol.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AnisotropicRankZero/WittSphericalSectionLeftInvariantRationalParabol.lean#L17-L35

import Mathlib
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Definitions.hex_bc.hex_ae.Def_Development_AbelianVarietyTheory_Counterexamples_AnisotropicRankZero_WittSphericalSectionLeftInvariantRationalParabol
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AnisotropicResidueNonvanishing
variable {D : D7} {V V₀ : HSp D} {r : ℕ} (d : HypDec V V₀ r)

theorem GlobalTheory.AnisotropicResidueNonvanishing.absDet_rat (q : stab d) (hq : (q : GA D V) ∈ GQ V) : absDet d q = 1 := by sorry
