-- Prove2me | Theorems.hex_cc.hex_f7.Thm_UpperTheory_V_Ws_KPair_cg
-- name    : UpperTheory.V.Ws.KPair.cg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:59.026922+00:00
-- url     : https://prove2.me/theorems/ccf781f4-87e9-52fa-9a60-ecfe3d7302d2
-- title:
--   KPair: cg
-- statement:
--   The KPair construction uses the cg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FlagsAndDiagonals/WMConjDiagonal.lean#L165-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FlagsAndDiagonals/WMConjDiagonal.lean#L165-L175

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l}

theorem UpperTheory.V.Ws.KPair.cg {D : Raw Ω c} {𝔞 : Amb l} {r u} (h : KPair D 𝔞 r u) (pr : Bool) (g : G ℚ Ω) :
    Cg (maximalIdeal 𝔞.V) (adj (wM 𝔞.V pr) * r g * wM 𝔞.V pr) (Matrix.diagonal fun i => 𝔞.a c (chi D pr i g)) := by sorry
