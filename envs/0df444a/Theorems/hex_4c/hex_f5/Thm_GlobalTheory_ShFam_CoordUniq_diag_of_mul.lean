-- Prove2me | Theorems.hex_4c.hex_f5.Thm_GlobalTheory_ShFam_CoordUniq_diag_of_mul
-- name    : GlobalTheory.ShFam.CoordUniq.diag_of_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:45:20.887742+00:00
-- url     : https://prove2.me/theorems/4cf56609-6076-5abd-8188-26d48058be10
-- title:
--   Coord Uniq: diag of mul
-- statement:
--   The Coord Uniq construction uses the diag of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsLocalHomOfAlgebraic.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsLocalHomOfAlgebraic.lean#L32-L37

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_66.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLocalHomOfAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.TrueGeo GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.CoordUniq
variable {K : Type} [Field K] {m n : ℕ}

theorem GlobalTheory.ShFam.CoordUniq.diag_of_mul {T₂ M : Fin m → Fin m → K} (h₂ : ∀ i k, i < k → T₂ i k = 0) (hM : ∀ i k, i < k → M i k = 0)
    (i : Fin m) : ∑ j, T₂ i j * M j i = T₂ i i * M i i := by sorry
