-- Prove2me | Theorems.hex_75.hex_42.Thm_Formalism_L2_fixed_of_cO
-- name    : Formalism.L2.fixed_of_cO
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:45:32.532401+00:00
-- url     : https://prove2.me/theorems/7542b1f0-8a05-5fd0-b208-c486e0a60b60
-- title:
--   L2: fixed of c O
-- statement:
--   The L2 construction uses the fixed of c O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverSplit.lean#L149-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverSplit.lean#L149-L150

import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_5d.hex_04.Def_ReciprocityTheory_Automorphisms_InstMainA
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_fa.hex_eb.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP
open Formalism Formalism.L2
variable {D : D7}
local notation "cO" => IsCMField.ringOfIntegersComplexConj D.host.E
local notation "Fp" => maximalRealSubfield D.host.E

theorem Formalism.L2.fixed_of_cO {x : 𝓞 D.host.E} (hx : cO x = x) : ∃ y : 𝓞 Fp, algebraMap (𝓞 Fp) (𝓞 D.host.E) y = x := by sorry
