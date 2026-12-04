-- Prove2me | Theorems.hex_52.hex_ec.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZonalExists_exists_isZonal
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists.exists_isZonal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:09:56.131593+00:00
-- url     : https://prove2.me/theorems/52ec51df-07cf-5f6f-b3f0-eddabdb6768d
-- title:
--   Zonal Exists: exists is Zonal
-- statement:
--   The Zonal Exists construction uses the exists is Zonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsZonalSphericalFunctionUnramifiedUnitary.lean#L52-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsZonalSphericalFunctionUnramifiedUnitary.lean#L52-L95

import Mathlib
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsZonalSphericalFunctionUnramifiedUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG (IsUnramInv GU KU Hecke dosetInd)
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists
open Formalism.UG

theorem GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists.exists_isZonal : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L)
    (σ : L →+* L) (q n : ℕ), IsUnramInv ϖ σ q → ∀ α : Fin (n / 2) → ℂˣ, ∃ w : GU σ n → ℂ,
      GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables.IsZonal ϖ q α w := by sorry
