-- Prove2me | Theorems.hex_7e.hex_fb.Thm_GlobalTheory_DepthMono_subst_exp_hom
-- name    : GlobalTheory.DepthMono.subst_exp_hom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:49:29.076693+00:00
-- url     : https://prove2.me/theorems/7efb1746-3cd1-57c0-8f0d-d8cc52da93bb
-- title:
--   Depth Mono: subst exp hom
-- statement:
--   The Depth Mono construction uses the subst exp hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupDetPowDepthLeOfIntegralLogHom.lean#L56-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupDetPowDepthLeOfIntegralLogHom.lean#L56-L68

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_8a.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtCoeffSingleSubst
import Definitions.hex_f2.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDetPowDepthLeOfIntegralLogHom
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
open NumberField MvPowerSeries IsLocalRing ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes GlobalTheory.PrimePart ReciprocityTheory.ChartRestriction.G.Sh
open GlobalTheory GlobalTheory.DepthMono
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}

theorem GlobalTheory.DepthMono.subst_exp_hom {τ : Type} {d d' : ℕ} {G : LogFGL v d} {G' : LogFGL v d'}
    {φ : Fin d' → MvPowerSeries (Fin d) C} {M : Matrix (Fin d') (Fin d) C} (hφ : IsIntHom G G' φ M)
    {L : Fin d → MvPowerSeries τ C} (hL0 : ∀ e, constantCoeff (L e) = 0) (c : Fin d') :
    subst (fun e => (subst L (expOf G e) : MvPowerSeries τ C)) (φ c) =
      (subst (fun b => ∑ a, M b a • L a) (expOf G' c) : MvPowerSeries τ C) := by sorry
