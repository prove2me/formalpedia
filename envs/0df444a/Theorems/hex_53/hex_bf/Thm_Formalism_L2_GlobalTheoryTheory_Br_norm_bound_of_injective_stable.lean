-- Prove2me | Theorems.hex_53.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_Br_norm_bound_of_injective_stable
-- name    : Formalism.L2.GlobalTheoryTheory.Br.norm_bound_of_injective_stable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:20:15.964461+00:00
-- url     : https://prove2.me/theorems/53bf3ec7-ad05-5a92-8097-aa11c7e71782
-- title:
--   Br: norm bound of injective stable
-- statement:
--   The Br construction uses the norm bound of injective stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormBoundOfInjectiveStable.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormBoundOfInjectiveStable.lean#L32-L33

import Definitions.hex_e9.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfTorsionCharacter
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_cf.hex_2f.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfInjectiveStable
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms

theorem Formalism.L2.GlobalTheoryTheory.Br.norm_bound_of_injective_stable (h1 : ClassMapInjective) (h2 : StabiliserMapBijective) : NormBoundAtInfinity := by sorry
