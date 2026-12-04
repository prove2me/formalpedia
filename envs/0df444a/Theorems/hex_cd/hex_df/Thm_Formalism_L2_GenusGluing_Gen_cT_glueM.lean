-- Prove2me | Theorems.hex_cd.hex_df.Thm_Formalism_L2_GenusGluing_Gen_cT_glueM
-- name    : Formalism.L2.GenusGluing.Gen.cT_glueM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:16:40.550665+00:00
-- url     : https://prove2.me/theorems/cddfab7a-13a4-5462-b960-49a0ff74fe6a
-- title:
--   Gen: c T glue M
-- statement:
--   The Gen construction uses the c T glue M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/GlueSmulSame.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/GlueSmulSame.lean#L36-L44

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

theorem Formalism.L2.GenusGluing.Gen.cT_glueM (σ : A →+* A) {e : A} (hσ : σ e = e) (M : Matrix m m A) :
    Formalism.UG.cT σ (glueM e M) = glueM e (Formalism.UG.cT σ M) := by sorry
