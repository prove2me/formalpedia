-- Prove2me | Theorems.hex_d3.hex_79.Thm_GlobalTheory_Unf_FB_quasiFam_bdd_on_compact
-- name    : GlobalTheory.Unf.FB.quasiFam_bdd_on_compact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:21:09.53466+00:00
-- url     : https://prove2.me/theorems/d3794c46-9abf-596e-b168-20ce196808f2
-- title:
--   FB: quasi Fam bdd on compact
-- statement:
--   The FB construction uses the quasi Fam bdd on compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/JacobiToBesselUnfoldedIntegrandIntegrable.lean#L24-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/JacobiToBesselUnfoldedIntegrandIntegrable.lean#L24-L42

import Mathlib
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_78.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_QuasiOfFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_43.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FubiniCompactQuotient
import Definitions.hex_8d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PairedFlatMapFamilyContinuousInvariantIntegralStatement
import Definitions.hex_bf.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldedTermBasePointEqFlatMapPairingStatement
import Definitions.hex_08.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldedBesselJacobiIntegralAbsLeStatement
import Definitions.hex_31.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalUnitarySubgroupCountableDiscreteFundDomaStatement
import Definitions.hex_b3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselBasePointIsUnfoldingBasePointSpecStatement
import Definitions.hex_a6.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicMatrixQuotientPeriodicIntegralContinuousPaStatement
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingLevelsAndStepsHaarMeasuresExistStatement
import Definitions.hex_9a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselUnfoldedIntegrandIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf GlobalTheory.Unf.FB
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FB

theorem GlobalTheory.Unf.FB.quasiFam_bdd_on_compact {D : D7} {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {S L : HSp D}
    (v : VolM D L.rank S.rank) {Y : GA D S → WO S L → ℂ} (hY : IsQuasiFam ψ S L Y) {K : Set (GA D S)}
    (hK : IsCompact K) : ∃ M : ℝ, ∀ h ∈ K, ∀ w, ‖Y h w‖ ≤ M := by sorry
