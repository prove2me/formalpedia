-- Prove2me | Theorems.hex_88.hex_04.Thm_Formalism_L2_DIV_stdFrameHermAt
-- name    : Formalism.L2.DIV.stdFrameHermAt
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T07:35:22.647114+00:00
-- url     : https://prove2.me/theorems/8804095c-24b6-487f-a444-95e3aeb7987d
-- title:
--   DIV: std Frame Herm At
-- statement:
--   The DIV construction uses the std Frame Herm At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/FramesLemmas.lean#L130-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/FramesLemmas.lean#L130-L132

import Mathlib
import Definitions.hex_f5.hex_30.Def_Formalism_LocalToGlobal_Divisibility_Frames
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder MatrixOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues

theorem Formalism.L2.DIV.stdFrameHermAt : StdFrameHermAt := by sorry
