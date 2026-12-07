-- Prove2me | Theorems.hex_d9.hex_06.Thm_Formalism_L2_GlobalTheoryTheory_Br_norm_bound_of_torsion_character
-- name    : Formalism.L2.GlobalTheoryTheory.Br.norm_bound_of_torsion_character
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:41:48.39439+00:00
-- url     : https://prove2.me/theorems/d906263c-e9a9-5816-936d-e1b78bb470bd
-- title:
--   Br: norm bound of torsion character
-- statement:
--   The Br construction uses the norm bound of torsion character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormBoundOfTorsionCharacter.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormBoundOfTorsionCharacter.lean#L75-L76

import Definitions.hex_bd.hex_95.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_IsUnitBZMap
import Definitions.hex_e9.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfTorsionCharacter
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
open MvPolynomial Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix NumberField
open scoped ComplexOrder

theorem Formalism.L2.GlobalTheoryTheory.Br.norm_bound_of_torsion_character (h1 : ClassMapInjective) (h2 : StabiliserMapBijective) (hT : ChiTors) : NormBoundAtInfinity := by sorry
