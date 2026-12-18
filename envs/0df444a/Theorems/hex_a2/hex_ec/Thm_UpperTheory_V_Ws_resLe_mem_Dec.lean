-- Prove2me | Theorems.hex_a2.hex_ec.Thm_UpperTheory_V_Ws_resLe_mem_Dec
-- name    : UpperTheory.V.Ws.resLe_mem_Dec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:50:49.752992+00:00
-- url     : https://prove2.me/theorems/a2ecd471-707c-5ddc-b1aa-70311e795834
-- title:
--   Ws: res Le mem Dec
-- statement:
--   The Ws construction uses the res Le mem Dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidueFlagPoints/ResLeMemDec.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidueFlagPoints/ResLeMemDec.lean#L54-L55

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

theorem UpperTheory.V.Ws.resLe_mem_Dec {F L : IntermediateField ℚ Ω} (hFL : F ≤ L) {A : ValuationSubring Ω} {g : G L Ω} :
    resLe hFL g ∈ Dec (F := F) A ↔ g ∈ Dec (F := L) A := by sorry
