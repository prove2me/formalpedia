-- Prove2me | Theorems.hex_9f.hex_95.Thm_GlobalTheory_PairingOfForm_eq_prod
-- name    : GlobalTheory.PairingOfForm.eq_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:12:48.842143+00:00
-- url     : https://prove2.me/theorems/9f9532a3-23d6-5e8f-b3b8-f7a4fff562c3
-- title:
--   Pairing Of Form: eq prod
-- statement:
--   The Pairing Of Form construction uses the eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/WeilPairingOfPolarisationFormLinComb.lean#L205-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/WeilPairingOfPolarisationFormLinComb.lean#L205-L272

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_58.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoCubeLBOfWeilIsAdjoint
import Definitions.hex_0c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilPairingOfPolarisationFormLinComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
open GlobalTheory GlobalTheory.PairingOfForm
open ReciprocityTheory.ChartRestriction.G.Out CommutatorPairing DescentPairing PrimNorm AdjointOfPairing
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable {L : LB A.left} (hL : L.IsLB) {T : Over S} (x : T ⟶ A)
variable [IsCommMonObj A]

theorem GlobalTheory.PairingOfForm.eq_prod (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {L : RigLB A} (cb : CubicalStr A L)
    (p₀ : T.left) (hT : ∀ p : T.left, p = p₀) (n : ℕ) (hx : x ^ n = 1) (y : T ⟶ A) (hy : y ^ n = 1)
    {I : Type} [Fintype I] (φ : I → (A ⟶ A)) (hφ : ∀ i, IsMonHom (φ i)) (ε : I → ℤ) (s : A ⟶ A) [IsMonHom s]
    (hs : LBIso (abelian₂ A (LB.LinComb L.L (fun i => (φ i).left) ε)) (cubeLB A ![fst A A, snd A A ≫ s] L.L))
    (c : I → Γ(T.left, ⊤)ˣ) (hc : ∀ i, WeilIs A L.L n (x ≫ φ i) (y ≫ φ i) (c i)) (d : Γ(T.left, ⊤)ˣ)
    (hd : WeilIs A L.L n x (y ≫ s) d) : d = ∏ i, c i ^ ε i := by sorry
