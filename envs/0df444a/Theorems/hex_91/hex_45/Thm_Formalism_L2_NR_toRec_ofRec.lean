-- Prove2me | Theorems.hex_91.hex_45.Thm_Formalism_L2_NR_toRec_ofRec
-- name    : Formalism.L2.NR.toRec_ofRec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:37:08.382677+00:00
-- url     : https://prove2.me/theorems/91457895-af3d-53f6-b8f3-089e2d687e52
-- title:
--   NR: to Rec of Rec
-- statement:
--   The NR construction uses the to Rec of Rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RhoDefs.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RhoDefs.lean#L54-L57

import Definitions.hex_28.hex_19.Def_Formalism_LocalToGlobal_GaloisLevelStructure_NGalTied
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e8.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RhoDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual NumberField IsDedekindDomain Polynomial
open Formalism Formalism.L2 Formalism.L2.NR
variable {E Ω L : Type} [Field E] [Field Ω] [Algebra E Ω] [Field L]

theorem Formalism.L2.NR.toRec_ofRec (j : E ≃+* L) (k : AlgebraicClosure L ≃+* Ω) (hk : FrameOver j k) (g : Ω ≃ₐ[E] Ω) :
    toRec j k hk (ofRec j k hk g) = g := by sorry
