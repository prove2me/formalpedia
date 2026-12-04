-- Prove2me | Theorems.hex_53.hex_6d.Thm_UpperTheory_V_Loc_Dat3_IsType_conj
-- name    : UpperTheory.V.Loc.Dat3.IsType.conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:14:28.899168+00:00
-- url     : https://prove2.me/theorems/536d9958-185d-5d58-918b-dd2442b3c95f
-- title:
--   Is Type: conj
-- statement:
--   The Is Type construction uses the conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeConj.lean#L113-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeConj.lean#L113-L125

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_28.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeConj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc UpperTheory.V.U3

theorem UpperTheory.V.Loc.Dat3.IsType.conj {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]
    {D : Dat3 l O} {B : Type} [CommRing B] [Algebra O B] [Algebra ℚ_[l] B] {r : GQ l →* GG 3 B}
    (hm : HasMult D.η r) (h : GL (Fin 3) B) (H : D.IsType r) : D.IsType (conjBy h r) := by sorry
