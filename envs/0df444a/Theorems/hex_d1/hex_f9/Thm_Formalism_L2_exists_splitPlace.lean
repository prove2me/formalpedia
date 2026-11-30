-- Prove2me | Theorems.hex_d1.hex_f9.Thm_Formalism_L2_exists_splitPlace
-- name    : Formalism.L2.exists_splitPlace
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:45:31.842108+00:00
-- url     : https://prove2.me/theorems/d1f98146-e8ae-51c6-af5e-6a9f38c629a8
-- title:
--   L2: exists split Place
-- statement:
--   The L2 construction uses the exists split Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverSplit.lean#L155-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverSplit.lean#L155-L255

import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_5d.hex_04.Def_ReciprocityTheory_Automorphisms_InstMainA
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_fa.hex_eb.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverSplit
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
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

theorem Formalism.L2.exists_splitPlace (v : PlE D.host) (x0 : 𝓞 D.host.E) (hx0 : x0 ∈ v.asIdeal) (hc0 : cO x0 ∉ v.asIdeal) :
    ∃ s : SplitPlace D.host.E, s.v = belowE v := by sorry
