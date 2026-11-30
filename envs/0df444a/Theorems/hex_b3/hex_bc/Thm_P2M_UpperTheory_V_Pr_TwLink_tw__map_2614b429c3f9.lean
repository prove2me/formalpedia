-- Prove2me | Theorems.hex_b3.hex_bc.Thm_P2M_UpperTheory_V_Pr_TwLink_tw__map_2614b429c3f9
-- name    : P2M_UpperTheory_V_Pr_TwLink_tw__map_2614b429c3f9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:57:55.359931+00:00
-- url     : https://prove2.me/theorems/b3bc121e-021a-54c0-977e-b4938da69bc6
-- title:
--   P2 M Upper Theory V Pr Tw Link tw  map 2614b429c3f9: P2 M Upper Theory V Pr Tw Link tw  map 2614b429c3f9
-- statement:
--   The P2 M Upper Theory V Pr Tw Link tw  map 2614b429c3f9 construction uses the P2 M Upper Theory V Pr Tw Link tw  map 2614b429c3f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/PhiMaps.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/PhiMaps.lean#L30-L35

import Definitions.hex_8c.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SecondThirdPrimeConditionTransferAlt
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_54.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PhiMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.W UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.Pr
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]
  {F : Frame l (ResidueField O)} {n : ℕ} {G : W.GFrame l} {r : W.Resid G O n} (K : TwLink F r)
  {A A' : Type} [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A']

theorem P2M_UpperTheory_V_Pr_TwLink_tw__map_2614b429c3f9 (f : A →ₐ[O] A') (ρ : NRep F n A) (v : G.Vl) (i : Fin n) :
    pushCh (f : A →+* A') (K.twψ ρ v i) = K.twψ (ρ.map (f : A →+* A')) v i := by sorry

alias «UpperTheory».«V».«Pr».«TwLink».«twψ_map» := P2M_UpperTheory_V_Pr_TwLink_tw__map_2614b429c3f9
