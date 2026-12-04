-- Prove2me | Theorems.hex_6a.hex_e5.Thm_Formalism_L2_GenusGluing_Gen_weakApproxAll_of
-- name    : Formalism.L2.GenusGluing.Gen.weakApproxAll_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:11:51.597153+00:00
-- url     : https://prove2.me/theorems/6ae50a3b-5829-59f0-9ed9-147424db50bd
-- title:
--   Gen: weak Approx All of
-- statement:
--   The Gen construction uses the weak Approx All of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/WeakApproxAllOf.lean#L147-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/WeakApproxAllOf.lean#L147-L149

import Definitions.hex_68.hex_ad.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FactsW
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Definitions.hex_e5.hex_e6.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_WeakApproxAllOf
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

theorem Formalism.L2.GenusGluing.Gen.weakApproxAll_of : ShiftDiag → CayleyStep → IntAtInv → WeakApproxAll := by sorry
