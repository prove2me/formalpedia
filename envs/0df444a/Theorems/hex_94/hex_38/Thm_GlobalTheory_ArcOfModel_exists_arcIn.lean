-- Prove2me | Theorems.hex_94.hex_38.Thm_GlobalTheory_ArcOfModel_exists_arcIn
-- name    : GlobalTheory.ArcOfModel.exists_arcIn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:56:51.410712+00:00
-- url     : https://prove2.me/theorems/94384f73-aec1-5e39-8004-0269c5bf8ae3
-- title:
--   Arc Of Model: exists arc In
-- statement:
--   The Arc Of Model construction uses the exists arc In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsArcInTraceArc.lean#L219-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsArcInTraceArc.lean#L219-L299

import Mathlib
import Definitions.hex_03.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnalyticTorusPointBaseEqHolUnifEx
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_8e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValues
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_b4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumOf
import Definitions.hex_5c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcLiftExtensionLargerClosedField
import Definitions.hex_c7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcInTraceArc
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcOfModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TorusExt ArcExt
open scoped CategoryTheory.Obj
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]

theorem GlobalTheory.ArcOfModel.exists_arcIn (hL : Laws) (hL₂ : Laws2) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    (D : Datum H) (l : Geo.Tor.Level H) {c : Coeff l} {O : Type} [CommRing O] (β : O →+* c.F) (b : O →+* ℂ)
    (P : PolAV (Sp ℂ)) (rig : LB.Gen (P.L.pull (eSec P.A))) (rig_gen : rig.IsGen)
    (cub : CubicalStr P.A ⟨P.L, rig, P.isLB, rig_gen⟩)
    (sym : LB.Gen (LB.LinComb P.L (K := Fin 2) ![(ι[P.A]).left, 𝟙 P.A.left] ![1, -1])) (sym_gen : sym.IsGen)
    (sym_rig : LB.Gen.Corr P.L _ _ _ _ (LB.pullGen P.L _ _ sym (eSec P.A)) (LB.oneGen P.L)) :
    letI := H.starRing
    ∀ (oa : P.OAct (𝓞 E)),
      (∃ w : LB.Gen (LB.LinComb P.L (K := Fin 4)
          ![(padd P.A (𝟙 _) (oa.act H.w0)).left, 𝟙 P.A.left, (oa.act H.w0).left, (toUnit P.A ≫ η[P.A]).left]
          ![1, -2, -1, 2]),
        w.IsGen ∧ LB.Gen.Corr P.L _ _ _ _ (LB.pullGen P.L _ _ w (eSec P.A)) (LB.oneGen P.L)) →
    ∀ (A : AnArc (𝓞 E)) (u : HolUnif P.A P.L A.gB) (lam : u.Λ = A.abelian₂),
      u.IsAH A.Hm (fun m => A.chi ⟨m, lam.le m.2⟩) → u.IsRig rig →
      (∀ j : ℕ, 1 ≤ j → ∀ θ, u.IsThetaFn A.Hm (fun m => A.chi ⟨m, lam.le m.2⟩) j θ → ∃ s, u.IsFnPow j s θ) →
      (∀ (x : 𝓞 E) z, u.ex (A.F x z) = u.ex z ≫ oa.act x) →
      (∀ y, (A.psi y : ℂ) = eTwoPi (A.T y (H.w0 • y))) → Nontrivial A.X → (∀ y y', (2 * l.M' : ℤ) ∣ A.be y y') →
    ∀ (D' : Datum H) (gam : D'.La ≃ₗ[𝓞 E] A.La), (∀ v v', A.EF (gam v) (gam v') = D'.EF v v') →
    ∀ (t : D.La → D'.La) (f : ℕ → D.La →ₗ[𝓞 E] D'.La) (ν : ℕ → ℤ),
      (∀ n m : ℕ, 0 < n → 0 < m → ∀ v, ∃ e, f (n * m) v = f n v + n • e) →
      (∀ n : ℕ, 0 < n → ∀ v, (∃ e, f n v = n • e) → ∃ e, v = n • e) →
      (∀ n : ℕ, 0 < n → ∀ v', ∃ v e, v' = f n v + n • e) →
      (∀ n : ℕ, 0 < n → ∀ v v', (n : ℤ) ∣ D'.EF (f n v) (f n v') - ν n * D.EF v v') →
      (∀ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La), ∃ e, f l.M v = t v + l.M • e) →
      (∀ v, ∃ e, f l.A v = t v + l.A • e) →
      (∀ z : O, ((β z : c.F) : ℂ) = zeta l.A → b z = Complex.exp (-(2 * Real.pi * Complex.I) * (ν l.A : ℂ) / l.A)) →
      (∀ r : O, ((β r : c.F) : ℂ) = H.rt0 → ∀ τ : 𝓞 E →+* ℂ, ∃ n, LieMult (ofRingAct oa.toRingAct) (𝟙 (Sp ℂ)) τ n ∧
        n + Module.finrank (𝓞 E) A.X = if τ H.rt = b r then D.p else D.q) →
    ∃ (a : ArcIn D l β ℂ b) (Λ : GtAn a) (hA : Λ.A = A),
      a.D₀.P = P ∧ HEq a.D₀.rig rig ∧ HEq a.D₀.cub cub ∧ HEq a.D₀.sym sym ∧ HEq a.oa.onB oa ∧ HEq Λ.u u ∧
      (∀ v, QkExt (algebraMap _ ℂ) (a.eta v) (Λ.toGtDict.qk l.M (cast (congrArg AnArc.La hA.symm) (gam (t v))))) ∧
      ∀ v, QkExt (algebraMap _ ℂ) (a.etaA v) (Λ.toGtDict.qk l.A (cast (congrArg AnArc.La hA.symm) (gam (t v)))) := by sorry
