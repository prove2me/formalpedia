-- Prove2me | Theorems.hex_91.hex_86.Thm_GlobalTheory_ChainPts_Cover_exists_chain
-- name    : GlobalTheory.ChainPts.Cover.exists_chain
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:47:13.985031+00:00
-- url     : https://prove2.me/theorems/9186b8ea-b8d4-5942-9fba-8ab4940b640a
-- title:
--   Cover: exists chain
-- statement:
--   The Cover construction uses the exists chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainCoverOfHyp.lean#L189-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainCoverOfHyp.lean#L189-L203

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_b1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationExtensionClosed
import Definitions.hex_40.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelRootsOfUnityStatement
import Definitions.hex_56.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainExistsStatement
import Definitions.hex_9a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainMapStatement
import Definitions.hex_ec.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SystemCoverOfChainsStatement
import Definitions.hex_d7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsNormalModelVectorBundleStatement
import Definitions.hex_e1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelLettersPullbackStatement
import Definitions.hex_e0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelFramesBaseChangeStatement
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechainPullbackStatement
import Definitions.hex_e3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelKernelVectorBundleStatement
import Definitions.hex_40.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelVectorBundleOfPresentationStatement
import Definitions.hex_53.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelChainCharPStatement
import Definitions.hex_86.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelChainCharPDualStatement
import Definitions.hex_52.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainCoverOfHyp
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Theta_PhiYupTied_kernel
import Theorems.hex_b6.hex_e4.Thm_GlobalTheory_FlagChain_exists_chain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.Cover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} [Fact p.Prime] {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z : LocM.Mdl Y i₀} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [CharP (ResidueField O) p] {B : Vert.Model O} {h : B.X ⟶ Z.X} {r o : ℕ} {x x' : Fin r → Letter Dw}
  {Lie Om : AM B (𝓞 E)} {sL : ∀ a : Fin Z.m, Fin r → Γ(Lie.V, h ⁻¹ᵁ (Z.U a).1)}
  {sO : ∀ a : Fin Z.m, Fin r → Γ(Om.V, h ⁻¹ᵁ (Z.U a).1)} {π : Γ(B.X, ⊤)}

theorem GlobalTheory.ChainPts.Cover.exists_chain (hL : IsEqLat Z h x false Lie sL) (hO : IsEqLat Z h x' true Om sO) (P : PreChain p o Lie Om π)
    (hJ : PtJ Z h x hL.2.2.1.frame π P.j.hom) (hR : PtR Z h x' hO.2.2.1.frame P.ρ.hom)
    (vbK : GlobalTheory.VB.IsVB (kernel P.ρ.hom) r) :
    ∃ Q : EqChain p B (𝓞 E) o, IsEqLatPres Z h x false Q.lw ∧ IsEqLatPres Z h x' true Q.oo := by sorry
