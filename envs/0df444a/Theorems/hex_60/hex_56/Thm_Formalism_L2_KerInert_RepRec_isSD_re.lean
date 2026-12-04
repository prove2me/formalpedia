-- Prove2me | Theorems.hex_60.hex_56.Thm_Formalism_L2_KerInert_RepRec_isSD_re
-- name    : Formalism.L2.KerInert.RepRec.isSD_re
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:03:05.20697+00:00
-- url     : https://prove2.me/theorems/60564ac5-dc7c-5086-9082-3ed22aac93d0
-- title:
--   Rep Rec: is SD re
-- statement:
--   The Rep Rec construction uses the is SD re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepAdmRec.lean#L84-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepAdmRec.lean#L84-L99

import Definitions.hex_08.hex_75.Def_Formalism_LocalToGlobal_InertKernelTheory_AdmRecOfTies
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_c6.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAdmRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.L2.GlobalTheoryTheory.Comp
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepRec
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {N : ℕ}

theorem Formalism.L2.KerInert.RepRec.isSD_re {n : ℕ} (h : N = n) {Λ : Submodule (𝓞 E) (Fin N → E)} (hΛ : IsSDLat E N Λ)
    (g : (Fin N → E) ≃ₗ[E] (Fin N → E)) (dt : (E ⊗[F] FiniteAdeleRing (𝓞 F) F)ˣ) :
    IsSDLat E n (Formalism.L2.PairingIndexBounds.F.PtD.re (F := F) h Λ g dt).N := by sorry
