-- Prove2me | Theorems.hex_bd.hex_5a.Thm_GlobalTheory_StdIsom_isDec_rescale
-- name    : GlobalTheory.StdIsom.isDec_rescale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:20:20.049912+00:00
-- url     : https://prove2.me/theorems/bd5a2c52-2f35-52f1-9e32-64630d5c13a4
-- title:
--   Std Isom: is Dec rescale
-- statement:
--   The Std Isom construction uses the is Dec rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianStdIsometryOfRationalIsometry.lean#L107-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianStdIsometryOfRationalIsometry.lean#L107-L130

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_45.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianStdIsometryOfRationalIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.StdIsom
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
variable {D : D7}

theorem GlobalTheory.StdIsom.isDec_rescale {Y X X' : HSp D} {ι : X'.V →ₗ[D.host.E] Y.V} {a ρ : ℕ} {z : Fin a → Y.V} {c : D.host.E}
    {e f : Fin ρ → Y.V} (h : IsDec Y X' ι z c e f) (φ : X.V →ₗ[D.host.E] X'.V) (hφ : HSpace.IsIsomEmb X X' φ)
    (hr : X.rank = X'.rank) (π : D.host.E) :
    IsDec Y X (ι ∘ₗ φ) (fun i => π • z i) (c * (π * star π)) e f := by sorry
