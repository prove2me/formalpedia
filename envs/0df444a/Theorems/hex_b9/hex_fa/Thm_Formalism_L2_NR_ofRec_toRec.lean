-- Prove2me | Theorems.hex_b9.hex_fa.Thm_Formalism_L2_NR_ofRec_toRec
-- name    : Formalism.L2.NR.ofRec_toRec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:37:08.681359+00:00
-- url     : https://prove2.me/theorems/b9fad6fc-d920-54b4-a4f5-525cfe08718a
-- title:
--   NR: of Rec to Rec
-- statement:
--   The NR construction uses the of Rec to Rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RhoDefs.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RhoDefs.lean#L59-L62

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

theorem Formalism.L2.NR.ofRec_toRec (j : E ≃+* L) (k : AlgebraicClosure L ≃+* Ω) (hk : FrameOver j k)
    (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) : ofRec j k hk (toRec j k hk σ) = σ := by sorry
