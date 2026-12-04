-- Prove2me | Theorems.hex_86.hex_2f.Thm_Formalism_L2_GenusGluing_Gen_glue_smul_same
-- name    : Formalism.L2.GenusGluing.Gen.glue_smul_same
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:15:07.435928+00:00
-- url     : https://prove2.me/theorems/862f2a95-f2b7-58f4-bf6a-5b9e47b1a80f
-- title:
--   Gen: glue smul same
-- statement:
--   The Gen construction uses the glue smul same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/GlueSmulSame.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/GlueSmulSame.lean#L59-L62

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
variable {A : Type} [CommRing A] {m : Type} [Fintype m] [DecidableEq m]

theorem Formalism.L2.GenusGluing.Gen.glue_smul_same {f e : A} (hfe : f * e = f) (M Y : Matrix m m A) :
    f • (glueM e M * Y) = f • (M * Y) := by sorry
