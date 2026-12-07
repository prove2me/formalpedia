-- Prove2me | Theorems.hex_9b.hex_f2.Thm_GlobalTheory_CompanionTheory_WeilDilation_nsg_div_norm
-- name    : GlobalTheory.CompanionTheory.WeilDilation.nsg_div_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:26:28.323107+00:00
-- url     : https://prove2.me/theorems/9bf2d2cd-efdb-5593-9084-f277f45337bd
-- title:
--   Weil Dilation: nsg div norm
-- statement:
--   The Weil Dilation construction uses the nsg div norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NsgDivNorm.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NsgDivNorm.lean#L18-L32

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_5b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NsgDivNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilDilation
variable {F E : Type} [Field F] [Field E] [Algebra F E]
open Classical

theorem GlobalTheory.CompanionTheory.WeilDilation.nsg_div_norm (c : F) (t : Eˣ) : nsg E (c / Algebra.norm F (t : E)) = nsg E c := by sorry
