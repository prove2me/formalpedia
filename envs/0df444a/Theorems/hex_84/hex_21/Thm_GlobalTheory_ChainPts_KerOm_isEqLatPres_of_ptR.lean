-- Prove2me | Theorems.hex_84.hex_21.Thm_GlobalTheory_ChainPts_KerOm_isEqLatPres_of_ptR
-- name    : GlobalTheory.ChainPts.KerOm.isEqLatPres_of_ptR
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:21:41.726588+00:00
-- url     : https://prove2.me/theorems/84218421-9bf7-537a-af7e-2b1889f7d5aa
-- title:
--   Ker Om: is Eq Lat Pres of pt R
-- statement:
--   The Ker Om construction uses the is Eq Lat Pres of pt R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalModelChainCharPDual.lean#L207-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalModelChainCharPDual.lean#L207-L240

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_88.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UltrametricCoefficientBound
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_b1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationExtensionClosed
import Definitions.hex_7b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelChainCharPDual
import Theorems.hex_f6.hex_0b.Thm_GlobalTheory_ChainPts_FrameNorm_valF_eq_valHom
import Theorems.hex_c4.hex_0c.Thm_GlobalTheory_ChainPts_FrameNorm_valHom_resG
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.KerOm
open GlobalTheory.VB (IsFrame IsVB)
open GlobalTheory.Twist (resM_resM app_resM resM_smul)
open GlobalTheory.ChainPts.FrameNorm (valHom valF_eq_valHom valHom_resG)

theorem GlobalTheory.ChainPts.KerOm.isEqLatPres_of_ptR : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} [Fact p.Prime] {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p} (Z : GlobalTheory.LocM.Mdl Y i₀) {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [CharP (ResidueField O) p] {B : GlobalTheory.Vert.Model O} (h : B.X ⟶ Z.X) {r : ℕ} (x : Fin r → Letter Dw) (oo : EPres B (𝓞 E)) (Q : B.X.Modules) (ρ : oo.E.V ⟶ Q) (hρ : oo.ψ.hom ≫ ρ = 0) (s : ∀ a : Fin Z.m, Fin r → Γ(oo.E.V, h ⁻¹ᵁ (Z.U a).1)) (hs : IsEqLat Z h x true oo.E s), oo.r = r → Epi ρ → (ShortComplex.mk oo.ψ.hom ρ hρ).Exact → PtR Z h x hs.2.2.1.frame ρ → IsEqLatPres Z h x true oo := by sorry
