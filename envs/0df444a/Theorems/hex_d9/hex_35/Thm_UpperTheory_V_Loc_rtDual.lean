-- Prove2me | Theorems.hex_d9.hex_35.Thm_UpperTheory_V_Loc_rtDual
-- name    : UpperTheory.V.Loc.rtDual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:42:05.995975+00:00
-- url     : https://prove2.me/theorems/d935f045-d20b-52c6-a424-c955b82126d8
-- title:
--   Loc: rt Dual
-- statement:
--   The Loc construction uses the rt Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/RtDual.lean#L164-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/RtDual.lean#L164-L196

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_96.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PtFinFinite
import Definitions.hex_5a.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RtPoints
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DualCr
import Definitions.hex_aa.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RtDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Published IsLocalRing Polynomial
open UpperTheory.V.Loc.RootDualTransport

theorem UpperTheory.V.Loc.rtDual :
    LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ) [Algebra O (PadicAlgCl l)] [IsScalarTower ℤ_[l] O (PadicAlgCl l)] (F : U.R →ₐ[O] DualNumber (PadicAlgCl l)), D.It U ≤ RingHom.ker F → IsLocPt (dualFst F) → tanCoc F U.r.hom ∈ finiteCocycles (MonoidHom.id _) (adRep (push (dualFst F) U.r.hom)) := by sorry
