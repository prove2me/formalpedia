-- Prove2me | Theorems.hex_55.hex_32.Thm_GlobalTheory_AdjointOfPairing_exists_gen_fibre
-- name    : GlobalTheory.AdjointOfPairing.exists_gen_fibre
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:55:15.07384+00:00
-- url     : https://prove2.me/theorems/5532b3c8-bc69-4781-a401-5b99267ee046
-- title:
--   Adjoint Of Pairing: exists gen fibre
-- statement:
--   The Adjoint Of Pairing construction uses the exists gen fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LbIsoCubeLBOfWeilIsAdjoint.lean#L88-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LbIsoCubeLBOfWeilIsAdjoint.lean#L88-L147

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_1a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenTranslEqPairing
import Definitions.hex_71.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIsGenOfInvariant
import Definitions.hex_6a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGenRosati
import Definitions.hex_4c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsMemNonzeroLocus
import Definitions.hex_58.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoCubeLBOfWeilIsAdjoint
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
open GlobalTheory GlobalTheory.AdjointOfPairing
open ReciprocityTheory.ChartRestriction.G.Out CommutatorPairing DescentPairing
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]

theorem GlobalTheory.AdjointOfPairing.exists_gen_fibre (hl : Laws) {k : Type} [Field k] [IsAlgClosed k] (P : PolAV (Sp k)) (a a' : P.A ⟶ P.A)
    [IsMonHom a] [IsMonHom a'] (n : ℕ) (hn : (n : k) ≠ 0) (x : 𝟙_ (Over (Sp k)) ⟶ P.A) (hx : x ^ n = 1)
    (H : ∀ (y : 𝟙_ (Over (Sp k)) ⟶ P.A) (c : Γ((𝟙_ (Over (Sp k))).left, ⊤)ˣ), y ^ n = 1 →
      WeilIs P.A P.L n (x ≫ a) y c → WeilIs P.A P.L n x (y ≫ a') c) :
    ∃ t : LB.Gen (LB.LinComb P.L
      (fun i => (lift (toUnit P.A ≫ x) (𝟙 P.A)).left ≫ rosatiφ P.A a a' i) rosatiε), t.IsGen := by sorry
