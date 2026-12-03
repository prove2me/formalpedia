-- Prove2me | Theorems.hex_ba.hex_0d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_UJ_of_hform
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.UJ_of_hform
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:28:30.626465+00:00
-- url     : https://prove2.me/theorems/ba0da2d2-a907-51b9-bfe9-e2c1ce9e321d
-- title:
--   Fr: UJ of hform
-- statement:
--   The Fr construction uses the UJ of hform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrSep.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrSep.lean#L78-L84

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.UJ_of_hform {n : Type} [Fintype n] [DecidableEq n] (σ : E →+* E) (J : Matrix n n E) (G : GL n E)
    (h : ∀ u w, hform σ J ((G : Matrix n n E) *ᵥ u) ((G : Matrix n n E) *ᵥ w) = hform σ J u w) : G ∈ UJ σ J := by sorry
