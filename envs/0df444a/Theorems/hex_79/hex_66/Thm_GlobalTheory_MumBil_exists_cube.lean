-- Prove2me | Theorems.hex_79.hex_66.Thm_GlobalTheory_MumBil_exists_cube
-- name    : GlobalTheory.MumBil.exists_cube
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:08:54.728765+00:00
-- url     : https://prove2.me/theorems/79661817-c729-5124-ad21-acdbb6bde559
-- title:
--   Mum Bil: exists cube
-- statement:
--   The Mum Bil construction uses the exists cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordLambdaBilinearIntegralCombinations.lean#L44-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordLambdaBilinearIntegralCombinations.lean#L44-L66

import Mathlib
import Definitions.hex_91.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinProdIsGen
import Definitions.hex_e7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordLambdaBilinearIntegralCombinations
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.MumBil
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}

theorem GlobalTheory.MumBil.exists_cube (hB : D.TauBimult) {T : Over (Spec (CommRingCat.of R))} (a b u : T ⟶ D.P.A) :
    ∃ t : LB.Gen (LB.LinComb D.P.L (Sum.elim (GlobalTheory.PolDeg.lamPts (a * b) u)
      (Sum.elim (GlobalTheory.PolDeg.lamPts a u) (GlobalTheory.PolDeg.lamPts b u)))
      (Sum.elim Oε (Sum.elim (fun i => -(1 * Oε i)) (fun i => -(1 * Oε i))))), t.IsGen ∧
    ∀ (ρ : TK R ⟶ T) (α β c : D.X), ρ ≫ a = DVR.cP D (TK R) α → ρ ≫ b = DVR.cP D (TK R) β →
      ρ ≫ u = DVR.cP D (TK R) c → ∀ (z : (TK R).left) (J : ((TK R).left ⟶ D.P.A.left) → D.P.L.ι),
      Good D.P.L z J → val t ρ.left z J = (val (D.tau (α + β) c) (𝟙 _) z J)⁻¹ *
        (val (D.tau α c) (𝟙 _) z J * val (D.tau β c) (𝟙 _) z J) := by sorry
