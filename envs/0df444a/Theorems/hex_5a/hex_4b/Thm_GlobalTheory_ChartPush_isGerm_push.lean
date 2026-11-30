-- Prove2me | Theorems.hex_5a.hex_4b.Thm_GlobalTheory_ChartPush_isGerm_push
-- name    : GlobalTheory.ChartPush.isGerm_push
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:05:18.50185+00:00
-- url     : https://prove2.me/theorems/5a4be5e7-6315-5081-bb67-b5759a7fee2b
-- title:
--   Chart Push: is Germ push
-- statement:
--   The Chart Push construction uses the is Germ push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/HarmonicValuesInvariantUniversalEndomorphism.lean#L570-L624
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/HarmonicValuesInvariantUniversalEndomorphism.lean#L570-L624

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjointnessSeriesOfFrames
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_77.hex_6c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBCNab
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartPush
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X}
  {t' : SAB H X'} {ρ : X' ⟶ X} (ν : SABMap t' t ρ)
variable {ν} {w : LB.Iso t'.PP.L (t.PP.L.pull ν.cm.F)}
open GlobalTheory.FrameAdjSeries
variable {S : Type} [CommRing S] {x0 : Sp S ⟶ X} {x0' : Sp S ⟶ X'}
variable {d : ℕ} {F : Fin d → MvPowerSeries (Fin 2 × Fin d) S} {act : 𝓞 E → Fin d → MvPowerSeries (Fin 1 × Fin d) S}
  {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber S) ⟶ t'.G.left)} {uvec : κ → Fin d → S}
  {x' : ∀ m, jOG x0' d m 1 ⟶ t'.G} {x : ∀ m, jOG x0 d m 1 ⟶ t.G}
variable {e' : ∀ m, FrTyG t' x0' d x' m} {e : ∀ m, FrTyG t x0 d x m}
variable {wP : PrimTyG t} {wP' : PrimTyG t'}

theorem GlobalTheory.ChartPush.isGerm_push (hG : GlobalFnsSt) (hA : IsAbelianScheme t'.G) (hw : w.IsGen)
    (hr : LB.Gen.Maps (LB.linCombIso w (K := PUnit.{1}) (fun _ => eSec t'.G) (fun _ => 1)) t'.PP.rig
      (ν.cm.rigPull t.PP.L t.PP.rig)) (hP : IsPrimG t wP) (hP' : IsPrimG t' wP')
    (hc : IsChartG t' x0' d F act tg uvec x') {tg₁ : κ → (Sp (DualNumber S) ⟶ t.G.left)}
    (hc₁ : IsChartG t x0 d F act tg₁ uvec x) (hx : ∀ m, (x' m).left ≫ ν.φ = (x m).left) (he : FrRel w e' e)
    (hg : ∀ m, (e m).IsGen) {pm : (Over.mk x0' ⊗ t'.G).left ⟶ (Over.mk x0 ⊗ t.G).left}
    (p₁ : pm ≫ (fst (Over.mk x0) t.G).left = (fst (Over.mk x0') t'.G).left)
    (p₂ : pm ≫ (snd (Over.mk x0) t.G).left = (snd (Over.mk x0') t'.G).left ≫ ν.φ) {k : ℕ}
    {s' : LB.Sec (LPow t'.G t'.PP.L k (Over.mk x0'))} {s : LB.Sec (LPow t.G t.PP.L k (Over.mk x0))}
    (hs : ∀ (Z : Scheme.{0}) (r : Z ⟶ (Over.mk x0' ⊗ t'.G).left) (z : Z) J J', Good t.PP.L z J → Good t'.PP.L z J' →
      sv t s (r ≫ pm) z J = (om w z J J' (r ≫ (snd (Over.mk x0') t'.G).left) ^ k).val * sv t' s' r z J')
    {f : MvPowerSeries (Fin 1 × Fin d) S} (h : IsGermG t' x0' d x' act e' wP' k s' f) :
    IsGermG t x0 d x act e wP k s f := by sorry
