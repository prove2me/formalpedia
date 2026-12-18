-- Prove2me | Theorems.hex_a2.hex_61.Thm_GlobalTheory_ChainDesc_Kap_map_res
-- name    : GlobalTheory.ChainDesc.Kap.map_res
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:25:39.47448+00:00
-- url     : https://prove2.me/theorems/a261b60d-3b5f-5c87-80ca-1e9a8f633b20
-- title:
--   Kap: map res
-- statement:
--   The Kap construction uses the map res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueCharPUnique.lean#L79-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueCharPUnique.lean#L79-L92

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_d4.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveMapsGlueAffineCoverStatement
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_0c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueCharPUnique
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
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
noncomputable section
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.Kap
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : GlobalTheory.Vert.Model O} {Λ : Type} [CommRing Λ]
variable {p h o : ℕ} [Fact p.Prime] {Lie Om : AM B Λ} {π : Γ(B.X, ⊤)} {γ : ℕ → Γ(B.X, ⊤)}
  {M : Λ →+* Matrix (Fin h) (Fin h) ℤ} {E : ℕ → B.X.Modules} {ι : ∀ n, E n ⟶ freeModule B.X (Fin h)}

theorem GlobalTheory.ChainDesc.Kap.map_res {n : ℕ} (hn : n < o) {Q : AM B Λ} {t : E n ⟶ Q.V}
    (k : IsQuot M (ι n) (latOf (ι (n + 1))) Q t) {W W' : B.X.Opens} (hW : IsAffineOpen W) (hle : W' ≤ W)
    {D : ChainOn p h o Lie Om π γ W} (hD : Fits ι D) {D' : ChainOn p h o Lie Om π γ W'} (r : ResMap hle D D')
    {G : B.X.Modules} {q : Lie.V ⟶ G} {ψ : Γ(Q.V, W) →+ Γ(G, W)} {χ : Γ(Q.V, W') →+ Γ(G, W')}
    (hψ : ∀ (s : Γ(E n, W)) (x : D.L n) (y : Γ(Lie.V, W)), x.1 = crd (ι n) W s →
      D.κ n (Submodule.Quotient.mk x) = Submodule.Quotient.mk y → ψ (t.app W s) = q.app W y)
    (hχ : ∀ (s : Γ(E n, W')) (x : D'.L n) (y : Γ(Lie.V, W')), x.1 = crd (ι n) W' s →
      D'.κ n (Submodule.Quotient.mk x) = Submodule.Quotient.mk y → χ (t.app W' s) = q.app W' y)
    (z : Γ(Q.V, W)) : χ (resM Q.V hle z) = resM G hle (ψ z) := by sorry
