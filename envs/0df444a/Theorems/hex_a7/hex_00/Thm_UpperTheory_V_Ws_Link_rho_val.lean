-- Prove2me | Theorems.hex_a7.hex_00.Thm_UpperTheory_V_Ws_Link_rho_val
-- name    : UpperTheory.V.Ws.Link.rho_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:43:33.563813+00:00
-- url     : https://prove2.me/theorems/a700bf79-9c62-5930-bc6f-103c220dcc12
-- title:
--   Link: rho val
-- statement:
--   The Link construction uses the rho val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidueFlagPoints/ResLeMemDec.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidueFlagPoints/ResLeMemDec.lean#L26-L29

import Definitions.hex_93.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CharacteristicPolynomialRoots_LeKerPt
import Definitions.hex_08.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidueFlagPoints_ResLeMemDec
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_95.hex_32.Thm_Formalism_L2_Pj_Par_F_le
import Theorems.hex_12.hex_e2.Thm_GlobalTheory_SplitHecke_rho_val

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
open UpperTheory.V.Ws.Link
variable (K : Link T c' h)

theorem UpperTheory.V.Ws.Link.rho_val (n : ℕ) (r : G T.F Ω →* M4 (PadicAlgCl l)) (g : G T.L Ω) :
    (K.rhoQ n r g : M4 (PadicAlgCl l)) = (K.twc n g : PadicAlgCl l) • r (resLe T.F_le g) := by sorry
