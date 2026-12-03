-- Prove2me | Theorems.hex_62.hex_56.Thm_GlobalTheory_HTW_SumJumps_tateDual_summand
-- name    : GlobalTheory.HTW.SumJumps.tateDual_summand
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:18:40.747032+00:00
-- url     : https://prove2.me/theorems/62566c89-6630-5bf4-bea3-f132584cecbb
-- title:
--   Sum Jumps: tate Dual summand
-- statement:
--   The Sum Jumps construction uses the tate Dual summand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FinrankAddOfBiprod.lean#L197-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FinrankAddOfBiprod.lean#L197-L218

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_ca.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TateDualCrystalline_c05f7fbdc389ae58
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_e1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankAddOfBiprod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.FrobeniusOrbits
open Module TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.SumJumps

theorem GlobalTheory.HTW.SumJumps.tateDual_summand : ∀ {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K] [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K] {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B] [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp] (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] {O : Type} [CommRing O] [Algebra O LL], Formalism.MainNotions.LocalSituation.fontCore PD → TateDualRule PD → GoodO (Qp := Qp) LL O → ∀ (A W Bk T : GRep G Qp LL O) (e : A.V ≃ₗ[LL] (W.V × Bk.V)) (Pr : W.V →ₗ[LL] T.V →ₗ[LL] LL) (τ : K →ₐ[Qp] LL) (J J' : Multiset ℤ), (∀ g v, e (A.ρ g v) = (W.ρ g (e v).1, Bk.ρ g (e v).2)) → IsCrys PD A.ρ → (∀ a, multV PD A.ρ τ a = ((J + J').count a : ℕ)) → (∀ a, multV PD Bk.ρ τ a = (J'.count a : ℕ)) → IsDual1 PD W.ρ T.ρ Pr → IsCrys PD T.ρ ∧ ∀ a, multV PD T.ρ τ a = ((J.map fun u => -u - 1).count a : ℕ) := by sorry
