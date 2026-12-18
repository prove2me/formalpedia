-- Prove2me | Theorems.hex_b5.hex_0a.Thm_GlobalTheory_Poinc_Sep_Coef_value_ne
-- name    : GlobalTheory.Poinc.Sep.Coef.value_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:15:26.360176+00:00
-- url     : https://prove2.me/theorems/b50a13e9-2dfb-55e1-bfb4-951e279a75b6
-- title:
--   Coef: value ne
-- statement:
--   The Coef construction uses the value ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionNe.lean#L62-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionNe.lean#L62-L77

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_37.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GsAppTopOfSection
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_da.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GmSpMapUnitOn
import Definitions.hex_ee.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishTorsion
import Definitions.hex_af.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralSectionUnitAt
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_d4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenOfIsoRel
import Definitions.hex_fd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionNe
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Coef
open GlobalTheory.UT
variable {V₁ : Type} [CommRing V₁] [IsDomain V₁] (D : DegPre V₁)

theorem GlobalTheory.Poinc.Sep.Coef.value_ne {K : Type} [Field K] (P : PolAV (Sp K)) (s : LB.Sec (LPow P.A P.L 1 (baseOver (Sp K))))
    (x : baseOver (Sp K) ⟶ P.A)
    (τ : LB.Gen (LB.LinComb P.L (Y := (baseOver (Sp K)).left) (K := Fin 1) (fun _ => x.left) (fun _ => 1)))
    (v : Γ((baseOver (Sp K)).left, ⊤)) (hv : IsValueAt P.A P.L 1 s x τ v) (hv0 : v ≠ 0) (z : Sp K) (j : Fin 1 → P.L.ι)
    (hz : (𝟙 (Sp K) : Sp K ⟶ Sp K) z ∈ LB.wchart P.L (fun _ : Fin 1 => x.left) j) :
    gs (Y := Sp K) (ptSecT P.A x).left z (LB.wchart P.L (fun _ : Fin 1 => (snd (baseOver (Sp K)) P.A).left) j) (s.f j) ≠ 0 := by sorry
