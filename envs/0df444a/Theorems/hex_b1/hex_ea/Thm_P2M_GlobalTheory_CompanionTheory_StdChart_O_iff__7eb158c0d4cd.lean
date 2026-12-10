-- Prove2me | Theorems.hex_b1.hex_ea.Thm_P2M_GlobalTheory_CompanionTheory_StdChart_O_iff__7eb158c0d4cd
-- name    : P2M_GlobalTheory_CompanionTheory_StdChart_O_iff__7eb158c0d4cd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:03:26.165683+00:00
-- url     : https://prove2.me/theorems/b1ea0c27-6284-5c51-947e-9eeadc1579be
-- title:
--   P2 M Global Theory Companion Theory Std Chart O iff  7eb158c0d4cd: P2 M Global Theory Companion Theory Std Chart O iff  7eb158c0d4cd
-- statement:
--   The P2 M Global Theory Companion Theory Std Chart O iff  7eb158c0d4cd construction uses the P2 M Global Theory Companion Theory Std Chart O iff  7eb158c0d4cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L43-L45

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_1c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRxSymm
import Definitions.hex_d9.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUpperHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal Matrix TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open PositivityTheory.RgEis ResidueKilled.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdChart
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_CompanionTheory_StdChart_O_iff__7eb158c0d4cd (hD : Dict) (σ : E →ₐ[F] E) (χ : (AF F ⊗[F] E)ˣ →* Circle) (z : AF F ⊗[F] E) :
    z ∈ (adCM σ χ).O ↔ ∀ v, compFin F E v z ∈ intLoc F E v := by sorry

alias «GlobalTheory».«CompanionTheory».«StdChart».«O_iff'» := P2M_GlobalTheory_CompanionTheory_StdChart_O_iff__7eb158c0d4cd
