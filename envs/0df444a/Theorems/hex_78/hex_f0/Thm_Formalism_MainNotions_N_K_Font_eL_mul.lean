-- Prove2me | Theorems.hex_78.hex_f0.Thm_Formalism_MainNotions_N_K_Font_eL_mul
-- name    : Formalism.MainNotions.N.K.Font.eL_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:47:29.441169+00:00
-- url     : https://prove2.me/theorems/78f073bd-155c-5d94-8d95-e873012ca380
-- title:
--   Font: e L mul
-- statement:
--   The Font construction uses the e L mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/IsDROfWpIso.lean#L137-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/IsDROfWpIso.lean#L137-L153

import Definitions.hex_8d.hex_f1.Def_Formalism_AdmissibleDesigns_MultVZeroOfSubsingleton
import Definitions.hex_7c.hex_bc.Def_Formalism_AdmissibleDesigns_LocCont
import Definitions.hex_0b.hex_78.Def_Formalism_AdmissibleDesigns_MsContW
import Definitions.hex_16.hex_5b.Def_Formalism_AdmissibleDesigns_IsDROfWpIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Font
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf Formalism.MainNotions.N.KDim NumberField IsDedekindDomain Formalism.NG Formalism.BasicNotions
variable {Kf LL : Type} [Field Kf] [Field LL] (f : Kf ≃+* LL) {n r t : ℕ}
  (e : (Fin n → Kf) ≃ₗ[Kf] (Fin r → Kf) × (Fin t → Kf))

theorem Formalism.MainNotions.N.K.Font.eL_mul (R : Matrix (Fin n) (Fin n) Kf) (P : Matrix (Fin r) (Fin r) Kf) (c : Fin t → Kf)
    (he : ∀ u, e (R.mulVec u) = (P.mulVec (e u).1, fun j => c j * (e u).2 j))
    (R' : Matrix (Fin n) (Fin n) LL) (P' : Matrix (Fin r) (Fin r) LL) (c' : Fin t → LL)
    (hR : ∀ a b, R' a b = f (R a b)) (hP : ∀ a b, P' a b = f (P a b)) (hc : ∀ j, c' j = f (c j))
    (v : Fin n → LL) :
    eL f e (R'.mulVec v) = (P'.mulVec (eL f e v).1, fun j _ => c' j * (eL f e v).2 j 0) := by sorry
