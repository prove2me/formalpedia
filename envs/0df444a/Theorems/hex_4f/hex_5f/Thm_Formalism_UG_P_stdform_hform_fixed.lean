-- Prove2me | Theorems.hex_4f.hex_5f.Thm_Formalism_UG_P_stdform_hform_fixed
-- name    : Formalism.UG.P.stdform_hform_fixed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T10:36:14.913521+00:00
-- url     : https://prove2.me/theorems/4f5fb5dd-0325-4033-9ad8-452d347b7eef
-- title:
--   P: stdform hform fixed
-- statement:
--   The P construction uses the stdform hform fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/Stdform.lean#L147-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/Stdform.lean#L147-L158

import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_13.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureExists
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.UG Formalism.UG.P
open Formalism.UG
variable {n : Type} [Fintype n] [DecidableEq n] {F E : Type} [Field F] [Field E] [Algebra F E]

theorem Formalism.UG.P.stdform_hform_fixed (σ : E →ₐ[F] E) (τ : E →+* ℂ)
    (hσ : τ.comp (σ : E →+* E) = (starRingEnd ℂ).comp τ) (J : Matrix n n E)
    (hJ : IsHerm (σ : E →+* E) J) (x : n → E) :
    σ (hform (σ : E →+* E) J x x) = hform (σ : E →+* E) J x x := by sorry
