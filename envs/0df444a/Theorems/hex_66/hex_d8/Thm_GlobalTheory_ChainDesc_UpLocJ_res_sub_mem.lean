-- Prove2me | Theorems.hex_66.hex_d8.Thm_GlobalTheory_ChainDesc_UpLocJ_res_sub_mem
-- name    : GlobalTheory.ChainDesc.UpLocJ.res_sub_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:59:47.983924+00:00
-- url     : https://prove2.me/theorems/66d8f888-abae-5697-a7fd-56ac345f119f
-- title:
--   Up Loc J: res sub mem
-- statement:
--   The Up Loc J construction uses the res sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackChainCoverAdditive.lean#L101-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackChainCoverAdditive.lean#L101-L116

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_6b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulMemOfMemSpanImage
import Definitions.hex_96.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverAdditive
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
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
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.UpLocJ

theorem GlobalTheory.ChainDesc.UpLocJ.res_sub_mem {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} {B B' : GlobalTheory.Vert.Model O}
    {Λ : Type} [CommRing Λ] {h o : ℕ} {Lie Om : AM B Λ} {π : Γ(B.X, ⊤)} {γ : ℕ → Γ(B.X, ⊤)}
    {M : Λ →+* Matrix (Fin h) (Fin h) ℤ} {C : ChainsBp p h o Lie Om π γ} {f : GlobalTheory.Vert.Model.Hom B' B}
    {g : ∀ U : AffOp B.X, Γ(B'.X, f.f ⁻¹ᵁ U.1) →+* U.Bp} {E : B'.X.Modules} {ι : E ⟶ freeModule B'.X (Fin h)}
    {Q : AM B' Λ} {t : E ⟶ Q.V} {j : (Scheme.Modules.pullback f.f).obj Lie.V ⟶ Q.V} (hS : IsSys C M) (hC : IsCov f g)
    (hQ : IsQuot M ι (baseOn h (f.f.appTop π)) Q t) {U U' : AffOp B.X} (hle : U'.1 ≤ U.1) (hU' : JUp C f g U' ι t j)
    {s : Γ(Lie.V, U.1)} {x : Γ(E, f.f ⁻¹ᵁ U.1)} (hx : t.app _ x = j.app _ (pullbackSections f.f Lie.V le_rfl s))
    {y : (C U).L 0} (hy : Submodule.Quotient.mk y = (C U).j (1 ⊗ₜ s)) :
    piMap (AffOp.res hle) (Fin h) (y.1 - piMap (g U) (Fin h) (crd ι _ x)) ∈ baseOf (cstBp U' π) h := by sorry
