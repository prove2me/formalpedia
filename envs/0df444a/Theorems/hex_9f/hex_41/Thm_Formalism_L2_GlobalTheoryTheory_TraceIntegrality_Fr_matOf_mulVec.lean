-- Prove2me | Theorems.hex_9f.hex_41.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_matOf_mulVec
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.matOf_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:28:32.555317+00:00
-- url     : https://prove2.me/theorems/9f41a3cc-6550-5950-97cc-c1af11a273f2
-- title:
--   Fr: mat Of mul Vec
-- statement:
--   The Fr construction uses the mat Of mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrSep.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrSep.lean#L69-L72

import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Definitions.hex_cf.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieSep
import Definitions.hex_f9.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieIdx
import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp Formalism.L2.Herm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.matOf_mulVec (S : HSpace E) (γ : S.V ≃ₗ[E] S.V) (u : Fin S.rank → E) :
    (matOf S γ : Matrix (Fin S.rank) (Fin S.rank) E) *ᵥ u = crd S (γ ((crd S).symm u)) := by sorry
