-- Prove2me | Theorems.hex_9c.hex_a7.Thm_Formalism_L2_DIV_mem_primesOf
-- name    : Formalism.L2.DIV.mem_primesOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:26:14.416908+00:00
-- url     : https://prove2.me/theorems/9ca7a0ea-8179-5f30-82ab-6ecdd25c76f9
-- title:
--   DIV: mem primes Of
-- statement:
--   The DIV construction uses the mem primes Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DefGroup.lean#L557-L561
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DefGroup.lean#L557-L561

import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_7e.hex_41.Def_Formalism_SatakeDualWeyl_DefsCS
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.DIV.mem_primesOf {a : 𝓞 E} {PP : Pl E} : PP ∈ primesOf a ↔ a ≠ 0 ∧ a ∈ PP.asIdeal := by sorry
