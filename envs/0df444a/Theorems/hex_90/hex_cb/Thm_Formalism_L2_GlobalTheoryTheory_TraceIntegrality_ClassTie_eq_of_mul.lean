-- Prove2me | Theorems.hex_90.hex_cb.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_ClassTie_eq_of_mul
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ClassTie.eq_of_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:44:25.870155+00:00
-- url     : https://prove2.me/theorems/90cba764-02c9-524e-9401-668c7989e7cb
-- title:
--   Class Tie: eq of mul
-- statement:
--   The Class Tie construction uses the eq of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieSep.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieSep.lean#L14-L22

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_cf.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieSep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.UG IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ClassTie.eq_of_mul {hc : CMData F E} {S : HSpace E} {Lb : Submodule (𝓞 E) (Fin S.rank → E)}
    {U : Subgroup (GL (Fin S.rank) (E ⊗[F] Formalism.L2.Herm.Af F))} {cls : Type} {stab : cls → Type}
    [∀ c, Group (stab c)] {lat : cls → Submodule (𝓞 E) S.V}
    (X : Formalism.L2.Herm.ClassTie hc S Lb U stab lat) {c c' : cls} (a k : Formalism.L2.Herm.UAf hc S)
    (ha : a ∈ Formalism.L2.Herm.UFin hc S) (hk : (k : GL (Fin S.rank) (E ⊗[F] Formalism.L2.Herm.Af F)) ∈ U)
    (h : X.y c' = a * X.y c * k) : c = c' := by sorry
