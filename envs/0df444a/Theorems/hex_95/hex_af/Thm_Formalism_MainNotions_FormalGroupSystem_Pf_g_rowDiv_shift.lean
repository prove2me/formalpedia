-- Prove2me | Theorems.hex_95.hex_af.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_g_rowDiv_shift
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.g_rowDiv_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:29:46.953149+00:00
-- url     : https://prove2.me/theorems/95afe085-2fd0-5b08-b79e-3af306adfb4d
-- title:
--   Pf: g row Div shift
-- statement:
--   The Pf construction uses the g row Div shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GShiftRowGenMonomial.lean#L131-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GShiftRowGenMonomial.lean#L131-L139

import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_8e.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GShiftRowGenMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {r : ℕ} (ht : Fin r → ℤ)
variable {ht}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.g_rowDiv_shift (R : Type*) [CommRing R] {n : ℕ} (H : ℤ) (a b : Fin r) (k : ℕ)
    (f : MvPolynomial (Fin r × Fin n) R) (hf : IsWeightedHomogeneous (htW ht n) f H) :
    IsWeightedHomogeneous (htW ht n) (rowDiv R a b k f) (H + k * (ht a - ht b)) := by sorry
