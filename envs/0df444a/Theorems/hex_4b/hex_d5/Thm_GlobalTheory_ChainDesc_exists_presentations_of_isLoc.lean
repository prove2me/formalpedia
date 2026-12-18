-- Prove2me | Theorems.hex_4b.hex_d5.Thm_GlobalTheory_ChainDesc_exists_presentations_of_isLoc
-- name    : GlobalTheory.ChainDesc.exists_presentations_of_isLoc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:26:29.881171+00:00
-- url     : https://prove2.me/theorems/4bd5655d-4384-5434-872d-16b625926568
-- title:
--   Chain Desc: exists presentations of is Loc
-- statement:
--   The Chain Desc construction uses the exists presentations of is Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueRootOfP.lean#L78-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueRootOfP.lean#L78-L160

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_20.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinatesMatrixActionFreeModuleStatement
import Definitions.hex_e2.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorThroughMonoLocalLiftsStatement
import Definitions.hex_1b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMatrixActionCoordinatesStatement
import Definitions.hex_ec.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueRootOfP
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
open GlobalTheory GlobalTheory.ChainDesc

theorem GlobalTheory.ChainDesc.exists_presentations_of_isLoc : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] (B : GlobalTheory.Vert.Model O) (Λ : Type) [CommRing Λ] (h o : ℕ) (Lie Om : AM B Λ) (π : Γ(B.X, ⊤)) (γ : ℕ → Γ(B.X, ⊤)) (M : Λ →+* Matrix (Fin h) (Fin h) ℤ) (E : ℕ → B.X.Modules) (ι : ∀ n, E n ⟶ freeModule B.X (Fin h)) (I : Type) (V : I → B.X.Opens) (D : ∀ i, ChainOn p h o Lie Om π γ (V i)), [CharZero O] → IsRootOfP p π (p - 1) → IsLoc M ι V D → ∃ (q l : ℕ → EPres B Λ) (tq : ∀ n, E n ⟶ (q n).mod.V) (tl : ∀ n, E n ⟶ (l n).mod.V), (∀ n ≤ o, IsQuot M (ι n) (baseOn h π) (q n).mod (tq n)) ∧ (∀ n < o, IsQuot M (ι n) (latOf (ι (n + 1))) (l n).mod (tl n)) ∧ ∀ n < o, IsExtA (q (n + 1)).mod (q n).mod (l n).mod := by sorry
