-- Prove2me | Theorems.hex_84.hex_a0.Thm_Formalism_L2_PairingIndexBounds_Ent_g_applyWord
-- name    : Formalism.L2.PairingIndexBounds.Ent.g_applyWord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:28:16.663305+00:00
-- url     : https://prove2.me/theorems/84a052a3-ccb8-43d5-9176-1dfdbee0dee4
-- title:
--   Ent: g apply Word
-- statement:
--   The Ent construction uses the g apply Word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L239-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L239-L246

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {r : ℕ} (ht : Fin r → ℤ)
variable {ht}

theorem Formalism.L2.PairingIndexBounds.Ent.g_applyWord (R : Type) [CommRing R] {n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ) (hν : Antitone ν)
    (w : List (Fin r × Fin r × ℕ)) :
    ∃ z : ℤ, IsWeightedHomogeneous (htW ht n) (applyWord R w (hw R hn ν)) z := by sorry
