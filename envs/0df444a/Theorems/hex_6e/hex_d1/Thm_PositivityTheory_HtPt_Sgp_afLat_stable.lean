-- Prove2me | Theorems.hex_6e.hex_d1.Thm_PositivityTheory_HtPt_Sgp_afLat_stable
-- name    : PositivityTheory.HtPt.Sgp.afLat_stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:29:34.605683+00:00
-- url     : https://prove2.me/theorems/6ed1d2bd-10c8-559e-93a0-b4c08f781c08
-- title:
--   Sgp: af Lat stable
-- statement:
--   The Sgp construction uses the af Lat stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsDualOf.lean#L240-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsDualOf.lean#L240-L277

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable {R : Type} [CommRing R]
variable {σ : 𝓞 E →+* R} {s : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → R}
variable {C : Type} [Field C] [Algebra R C]

theorem PositivityTheory.HtPt.Sgp.afLat_stable {p : ℕ} [NeZero p] (h : IsDualOf σ s)
    (φ : (Ix E n → ZMod p) ≃+ TestPt.NAdd E n p) (hφ : ∀ x, φ (co p x) = mkN p x)
    (M : Submodule R (TestPt.NAdd E n p → C))
    (hact : ∀ (a : 𝓞 E), ∀ f ∈ M, (fun x : TestPt.NAdd E n p => f fun i => Ideal.Quotient.mk _ a * x i) ∈ M)
    (MM : Submodule R ((Ix E n → ZMod p) → C)) (hMM : ∀ g, g ∈ MM ↔ ∃ f ∈ M, (fun x => f (φ x)) = g) :
    ∀ l ∈ afLat p MM, l ᵥ* (Jm n s * Pm n σ) ∈ afLat p MM := by sorry
