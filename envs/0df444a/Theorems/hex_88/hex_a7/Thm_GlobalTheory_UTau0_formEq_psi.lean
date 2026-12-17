-- Prove2me | Theorems.hex_88.hex_a7.Thm_GlobalTheory_UTau0_formEq_psi
-- name    : GlobalTheory.UTau0.formEq_psi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:14:38.09467+00:00
-- url     : https://prove2.me/theorems/88a78786-2348-5db5-9fa5-f310ad86e160
-- title:
--   UTau0: form Eq psi
-- statement:
--   The UTau0 construction uses the form Eq psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPsiGeneratorsDegenerationLawsSymmetricBala.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPsiGeneratorsDegenerationLawsSymmetricBala.lean#L16-L37

import Mathlib
import Definitions.hex_14.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BalTau
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_b6.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPullbackGeneratorSecondDifferenceStatement
import Definitions.hex_78.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPullbackGeneratorEvenValueStatement
import Definitions.hex_ba.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPsiGeneratorsDegenerationLawsSymmetricBala
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UTau0

theorem GlobalTheory.UTau0.formEq_psi {R : Type} [CommRing R] [IsDomain R] (D₀ : DegPre R) (f : D₀.P.A ⟶ D₀.P.A) [IsMonHom f]
    (x x' : 𝟙_ (Over (Sp R)) ⟶ D₀.P.A) (hx : x' = x ≫ f) :
    FormEq (Sum.elim (Sum.elim (PolDeg.lamPts x x') fun k => x.left ≫ w0φ D₀ f k) fun _ : PUnit => eSec D₀.P.A)
      (Sum.elim (Sum.elim PolDeg.negε w0ε) fun _ => (-1 : ℤ)) (fun _ : PUnit => x.left) (fun _ => (-1 : ℤ)) := by sorry
