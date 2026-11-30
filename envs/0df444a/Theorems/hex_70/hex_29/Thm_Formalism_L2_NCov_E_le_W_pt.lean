-- Prove2me | Theorems.hex_70.hex_29.Thm_Formalism_L2_NCov_E_le_W_pt
-- name    : Formalism.L2.NCov.E_le_W_pt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:51:21.036436+00:00
-- url     : https://prove2.me/theorems/7029e171-d3c3-5cb3-a6ea-37dc79af8a83
-- title:
--   NCov: E le W pt
-- statement:
--   The NCov construction uses the E le W pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L21-L22

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2 Formalism.L2.NCov
variable {O K V : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]

theorem Formalism.L2.NCov.E_le_W_pt (T : Subalgebra O (End K V)) (ψ : T →ₐ[O] O) : E T ψ ≤ W T (pt ψ) := by sorry
