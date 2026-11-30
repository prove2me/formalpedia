-- Prove2me | Theorems.hex_a4.hex_4a.Thm_Formalism_IndefR_Eqv_G5_hfin_exists_mat
-- name    : Formalism.IndefR.Eqv.G5.hfin_exists_mat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:41:55.329862+00:00
-- url     : https://prove2.me/theorems/a44a52f9-a427-51b7-80f2-15d55be9143f
-- title:
--   G5: hfin exists mat
-- statement:
--   The G5 construction uses the hfin exists mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/HfinExistsMat.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/HfinExistsMat.lean#L12-L18

import Definitions.hex_1f.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TnsIsTopologicalAddGroup
import Definitions.hex_db.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_HfinExistsMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.IndefR.Eqv.G5.hfin_exists_mat (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (γ : HFinIn (AF F) σ J) :
    ∃ g : GL (Fin M) E, Formalism.UG.bc (inclR (AF F)) g = ((γ : HR (AF F) σ J) : GL (Fin M) (AF F ⊗[F] E)) := by sorry
