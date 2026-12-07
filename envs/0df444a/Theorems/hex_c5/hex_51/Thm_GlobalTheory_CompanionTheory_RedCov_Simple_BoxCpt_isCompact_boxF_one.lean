-- Prove2me | Theorems.hex_c5.hex_51.Thm_GlobalTheory_CompanionTheory_RedCov_Simple_BoxCpt_isCompact_boxF_one
-- name    : GlobalTheory.CompanionTheory.RedCov.Simple.BoxCpt.isCompact_boxF_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:29:41.206671+00:00
-- url     : https://prove2.me/theorems/c551b58d-f702-5caa-80e8-2584e958e39f
-- title:
--   Box Cpt: is Compact box F one
-- statement:
--   The Box Cpt construction uses the is Compact box F one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicBoxCompact.lean#L24-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicBoxCompact.lean#L24-L39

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

theorem GlobalTheory.CompanionTheory.RedCov.Simple.BoxCpt.isCompact_boxF_one (F : Type) [Field F] [NumberField F] : IsCompact (boxF F 1) := by sorry
