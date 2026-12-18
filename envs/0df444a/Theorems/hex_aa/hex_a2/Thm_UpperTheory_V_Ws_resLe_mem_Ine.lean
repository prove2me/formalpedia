-- Prove2me | Theorems.hex_aa.hex_a2.Thm_UpperTheory_V_Ws_resLe_mem_Ine
-- name    : UpperTheory.V.Ws.resLe_mem_Ine
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:49:10.911626+00:00
-- url     : https://prove2.me/theorems/aaa20be0-2241-56ac-a3c0-d554a3ac2a3a
-- title:
--   Ws: res Le mem Ine
-- statement:
--   The Ws construction uses the res Le mem Ine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidueFlagPoints/ResLeMemDec.lean#L57-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidueFlagPoints/ResLeMemDec.lean#L57-L58

import Definitions.hex_93.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CharacteristicPolynomialRoots_LeKerPt
import Definitions.hex_08.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidueFlagPoints_ResLeMemDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp
open UpperTheory UpperTheory.V UpperTheory.V.Ws
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {D : Raw Ω c}
  {T : Tower D} {c' : Coef l} {h : c.O ≤ c'.O}

theorem UpperTheory.V.Ws.resLe_mem_Ine {F L : IntermediateField ℚ Ω} [NumberField F] [NumberField L] (hFL : F ≤ L) {A : ValuationSubring Ω} {g : G L Ω} :
    resLe hFL g ∈ Ine (F := F) A ↔ g ∈ Ine (F := L) A := by sorry
