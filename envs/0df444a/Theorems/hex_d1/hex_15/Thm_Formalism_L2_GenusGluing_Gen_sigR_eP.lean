-- Prove2me | Theorems.hex_d1.hex_15.Thm_Formalism_L2_GenusGluing_Gen_sigR_eP
-- name    : Formalism.L2.GenusGluing.Gen.sigR_eP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:15:07.43931+00:00
-- url     : https://prove2.me/theorems/d11529f0-bbd7-5b85-ae16-2a44aa3fe8c8
-- title:
--   Gen: sig R e P
-- statement:
--   The Gen construction uses the sig R e P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/GlueSmulSame.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/GlueSmulSame.lean#L83-L86

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.GenusGluing.Gen.sigR_eP [StarRing E] (hc : Formalism.BasicNotions.CMData F E) (P : HeightOneSpectrum (𝓞 F) → Prop) :
    Formalism.UG.sigR hc.sig (Formalism.L2.Herm.Af F) (eP E P) = eP E P := by sorry
