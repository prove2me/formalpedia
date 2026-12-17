-- Prove2me | Theorems.hex_60.hex_54.Thm_P2M_GlobalTheory_BoxFamSum_famMult_box__da53d7a4fceb
-- name    : P2M_GlobalTheory_BoxFamSum_famMult_box__da53d7a4fceb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:09:34.130582+00:00
-- url     : https://prove2.me/theorems/6054846f-95de-5957-8245-7d07818300fa
-- title:
--   P2 M Global Theory Box Fam Sum fam Mult box  da53d7a4fceb: P2 M Global Theory Box Fam Sum fam Mult box  da53d7a4fceb
-- statement:
--   The P2 M Global Theory Box Fam Sum fam Mult box  da53d7a4fceb construction uses the P2 M Global Theory Box Fam Sum fam Mult box  da53d7a4fceb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoxFamilyProductDegeneration.lean#L63-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoxFamilyProductDegeneration.lean#L63-L106

import Mathlib
import Definitions.hex_6a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBoxGenOfSection
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_86.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoxFamilyProductDegeneration
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd GlobalTheory.ProdUnif
open ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.BoxFamSum
variable {R : Type} [CommRing R] [IsDomain R] (F : Type) [Field F] [Algebra (FractionRing R) F]
variable {D D₁ D₂ : DegPre R} {p₁ : D.P.A ⟶ D₁.P.A} {p₂ : D.P.A ⟶ D₂.P.A} (q₁ : D.X →+ D₁.X) (q₂ : D.X →+ D₂.X)
  {w : LB.Iso D.P.L (extLB D₁.P.L D₂.P.L p₁.left p₂.left)}

theorem P2M_GlobalTheory_BoxFamSum_famMult_box__da53d7a4fceb (hrig : IsBoxGen w (𝟙 _) (𝟙 _) D.rig D₁.rig D₂.rig)
    (hpsi : ∀ x, IsBoxGen w (𝟙 _) (𝟙 _) (D.psi x) (D₁.psi (q₁ x)) (D₂.psi (q₂ x)))
    (k : ℕ) (α mu : D.X) (y : (TF (R := R) F).left) {J₁ J₂ J}
    (hJ₁ : Good D₁.P.L y J₁) (hJ₂ : Good D₂.P.L y J₂) (hJ : Good D.P.L y J) :
    (∏ a, om w y J₁ J₂ J ((DegPre.zF D F).left ≫ DegPre.deltaφ D F k α mu a) ^ DegPre.deltaε k a) *
      val (Z := (TF (R := R) F).left) (DegPre.famMult D F k mu α) (𝟙 _) y J =
      val (Z := (TF (R := R) F).left) (DegPre.famMult D₁ F k (q₁ mu) (q₁ α)) (𝟙 _) y J₁ *
        val (Z := (TF (R := R) F).left) (DegPre.famMult D₂ F k (q₂ mu) (q₂ α)) (𝟙 _) y J₂ := by sorry

alias «GlobalTheory».«BoxFamSum».«famMult_box₂» := P2M_GlobalTheory_BoxFamSum_famMult_box__da53d7a4fceb
