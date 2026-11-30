-- Prove2me | Theorems.hex_9e.hex_3e.Thm_GlobalTheory_CompanionTheory_IwahoriDatumGL_iwahoriGL
-- name    : GlobalTheory.CompanionTheory.IwahoriDatumGL.iwahoriGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:19:25.344069+00:00
-- url     : https://prove2.me/theorems/9e3e88f6-62e6-56ef-868c-bf83afe52887
-- title:
--   Iwahori Datum GL: iwahori GL
-- statement:
--   The Iwahori Datum GL construction uses the iwahori GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriGlCasselmanDatum.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriGlCasselmanDatum.lean#L108-L109

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Definitions.hex_af.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlCasselmanDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwahoriDatumGL
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)

theorem GlobalTheory.CompanionTheory.IwahoriDatumGL.iwahoriGL : PositivityTheory.SphericalProduct.IwahoriGL := by sorry
