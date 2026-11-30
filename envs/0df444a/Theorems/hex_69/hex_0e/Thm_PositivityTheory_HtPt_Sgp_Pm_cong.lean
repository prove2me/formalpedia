-- Prove2me | Theorems.hex_69.hex_0e.Thm_PositivityTheory_HtPt_Sgp_Pm_cong
-- name    : PositivityTheory.HtPt.Sgp.Pm_cong
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:29:37.575618+00:00
-- url     : https://prove2.me/theorems/690e1a7f-6b99-524f-9cb5-92b7c033d781
-- title:
--   Sgp: Pm cong
-- statement:
--   The Sgp construction uses the Pm cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsDualOf.lean#L189-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsDualOf.lean#L189-L202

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

theorem PositivityTheory.HtPt.Sgp.Pm_cong {p : ℕ} [NeZero p] {F : Type} [Field F] (pq : (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}) →+* F)
    (φ : (Ix E n → ZMod p) ≃+ TestPt.NAdd E n p) (hφ : ∀ x, φ (co p x) = mkN p x) (χ : F → R)
    (hχ : ∀ a, χ (pq (Ideal.Quotient.mk _ a)) - σ a ∈ Ideal.span {(p : R)}) (k : Fin n) (x : Ix E n → ZMod p) :
    (∑ j, Pm n σ k j * ((x j).val : R)) - χ (((TestPt.fromNAdd pq).comp φ.toAddMonoidHom) x k) ∈
      Ideal.span {(p : R)} := by sorry
