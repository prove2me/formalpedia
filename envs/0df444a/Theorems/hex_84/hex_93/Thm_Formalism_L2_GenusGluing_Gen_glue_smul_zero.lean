-- Prove2me | Theorems.hex_84.hex_93.Thm_Formalism_L2_GenusGluing_Gen_glue_smul_zero
-- name    : Formalism.L2.GenusGluing.Gen.glue_smul_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:43:47.118066+00:00
-- url     : https://prove2.me/theorems/8493c18b-a5c0-52b3-a380-0375ae4dc3ce
-- title:
--   Gen: glue smul zero
-- statement:
--   The Gen construction uses the glue smul zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/GlueSmulSame.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/GlueSmulSame.lean#L54-L57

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

theorem Formalism.L2.GenusGluing.Gen.glue_smul_zero {f e : A} (hfe : f * e = 0) (M Y : Matrix m m A) :
    f • (glueM e M * Y) = f • Y := by sorry
