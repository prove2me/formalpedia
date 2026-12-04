-- Prove2me | Theorems.hex_9d.hex_76.Thm_GlobalTheory_EighthPower_exists_isSharp
-- name    : GlobalTheory.EighthPower.exists_isSharp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:45:32.056481+00:00
-- url     : https://prove2.me/theorems/9d76a1d4-ca0e-5797-b5dc-3091ec91922d
-- title:
--   Eighth Power: exists is Sharp
-- statement:
--   The Eighth Power construction uses the exists is Sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsIsSharpAndPrim.lean#L144-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsIsSharpAndPrim.lean#L144-L220

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_d3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleFormBundlePowerOfPosDef
import Definitions.hex_29.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenOfIsLocallyNoetherian
import Definitions.hex_3a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SmoothIsMultiplicative
import Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSharpAndPrim
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.EighthPower
open MatrixBundle CechPic
variable {h g : ℕ} {W : Matrix (Fin 8) (Fin 8) ℤ} {J : Type} {k : ℕ} {o : Type} [CommRing o] {b : TBase o k}
  {S : Scheme.{0}} {s : S ⟶ Sp o}

theorem GlobalTheory.EighthPower.exists_isSharp (hG : Out.GlobalFnsSt) (a : J → Matrix (Fin 8) (Fin 8) ℤ)
    {bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] (Fin 8 → (Fin h ⊕ Fin h → ℤ))} (hW : IsE8 W) (hbas : IsSharpBasis W bas)
    (c : SiegPre h k (b.ζ : o) s)
    (hex : ∀ (P : Out.PolAV S) (x y : Out.baseOver S ⟶ P.A), x ^ k = 1 → y ^ k = 1 → ∃ c, Out.WeilIs P.A P.L k x y c)
    (hζ : b.ζ ^ k = 1) (hk : Odd k) (hc : c.Principal) (hd : SmoothOfRelativeDimension h c.A.hom) :
    ∃ t : TObj g k J b s, IsSharp W a bas t c := by sorry
