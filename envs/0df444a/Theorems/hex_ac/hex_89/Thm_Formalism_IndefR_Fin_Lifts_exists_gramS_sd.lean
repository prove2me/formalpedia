-- Prove2me | Theorems.hex_ac.hex_89.Thm_Formalism_IndefR_Fin_Lifts_exists_gramS_sd
-- name    : Formalism.IndefR.Fin.Lifts.exists_gramS_sd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:09:04.613766+00:00
-- url     : https://prove2.me/theorems/ac89a331-a6a9-56bb-80ca-9415b01f596f
-- title:
--   Lifts: exists gram S sd
-- statement:
--   The Lifts construction uses the exists gram S sd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LiftsGen.lean#L55-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LiftsGen.lean#L55-L118

import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_f9.hex_1d.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LiftsGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.Lifts
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm Formalism.L2.DIV
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}

theorem Formalism.IndefR.Fin.Lifts.exists_gramS_sd (hc : CMData F E) {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)}
    {β : GL (Fin n) (E ⊗[F] Af F)} (hJ : IsUnit J.det) (hspan : Submodule.span E (L : Set (Fin n → E)) = ⊤)
    (hsd : dualSet (hc.sig : E →+* E) J L = (L : Set (Fin n → E))) (hβ : IsFrame β L) :
    ∃ G : GL (Fin n) (intAf F E),
      (G : Matrix (Fin n) (Fin n) (intAf F E)).map (intAf F E).subtype = gramA hc J β := by sorry
