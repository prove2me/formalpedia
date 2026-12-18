-- Prove2me | Theorems.hex_52.hex_d6.Thm_GlobalTheory_ChainDesc_SheafPsi_mv_one
-- name    : GlobalTheory.ChainDesc.SheafPsi.mv_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:30:07.338709+00:00
-- url     : https://prove2.me/theorems/52d62942-817e-5d04-81bb-45cd64e81c2b
-- title:
--   Sheaf Psi: mv one
-- statement:
--   The Sheaf Psi construction uses the mv one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueCharPFibre.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueCharPFibre.lean#L33-L35

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_d4.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveMapsGlueAffineCoverStatement
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_d9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueCharPFibre
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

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
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.SheafPsi
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} [Fact p.Prime] {B : GlobalTheory.Vert.Model O}
  {Λ : Type} [CommRing Λ] {h o : ℕ} {Lie Om : AM B Λ} {π : Γ(B.X, ⊤)} {γ : ℕ → Γ(B.X, ⊤)}
  {M : Λ →+* Matrix (Fin h) (Fin h) ℤ} {E : ℕ → B.X.Modules} {ι : ∀ n, E n ⟶ freeModule B.X (Fin h)}
  {n : ℕ} {Q Q' : AM B Λ} {t : E n ⟶ Q.V} {t' : E (n + 1) ⟶ Q'.V}

theorem GlobalTheory.ChainDesc.SheafPsi.mv_one {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (x : Fin h → A) :
    mv φ 1 x = piMap φ (Fin h) x := by sorry
