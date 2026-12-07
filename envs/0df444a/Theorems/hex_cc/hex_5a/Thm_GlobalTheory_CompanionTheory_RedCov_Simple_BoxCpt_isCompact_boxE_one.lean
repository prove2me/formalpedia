-- Prove2me | Theorems.hex_cc.hex_5a.Thm_GlobalTheory_CompanionTheory_RedCov_Simple_BoxCpt_isCompact_boxE_one
-- name    : GlobalTheory.CompanionTheory.RedCov.Simple.BoxCpt.isCompact_boxE_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:31:11.812577+00:00
-- url     : https://prove2.me/theorems/cc5a10f6-101d-5bad-82be-3e3a7c3dc0cd
-- title:
--   Box Cpt: is Compact box E one
-- statement:
--   The Box Cpt construction uses the is Compact box E one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicBoxCompact.lean#L41-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicBoxCompact.lean#L41-L65

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
import Definitions.hex_41.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicBoxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple GlobalTheory.CompanionTheory.RedCov.Simple.BoxCpt

theorem GlobalTheory.CompanionTheory.RedCov.Simple.BoxCpt.isCompact_boxE_one (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] :
    IsCompact (boxE F E 1) := by sorry
