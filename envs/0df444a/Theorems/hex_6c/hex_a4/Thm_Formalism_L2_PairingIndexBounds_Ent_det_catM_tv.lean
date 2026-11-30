-- Prove2me | Theorems.hex_6c.hex_a4.Thm_Formalism_L2_PairingIndexBounds_Ent_det_catM_tv
-- name    : Formalism.L2.PairingIndexBounds.Ent.det_catM_tv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:22:39.636017+00:00
-- url     : https://prove2.me/theorems/6ca4bcf6-ba5a-5f79-bdb2-acd8dc7b2d1a
-- title:
--   Ent: det cat M tv
-- statement:
--   The Ent construction uses the det cat M tv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L596-L602
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L596-L602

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
variable {S : Type*} [CommRing S] {n : ℕ}

theorem Formalism.L2.PairingIndexBounds.Ent.det_catM_tv (l : ℕ) (i j : Fin n) (hij : i ≠ j) (c : S) (y : Matrix (Fin n) (Fin n) S) (x : Fin n → ℕ → S) :
    (catM l (Matrix.transvection i j c * y) x).det = (catM l y (mulC (Matrix.transvection i j (-c)) x)).det := by sorry
