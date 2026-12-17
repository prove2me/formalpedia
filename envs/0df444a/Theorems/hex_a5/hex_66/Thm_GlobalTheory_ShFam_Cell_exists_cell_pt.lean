-- Prove2me | Theorems.hex_a5.hex_66.Thm_GlobalTheory_ShFam_Cell_exists_cell_pt
-- name    : GlobalTheory.ShFam.Cell.exists_cell_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:23:06.9584+00:00
-- url     : https://prove2.me/theorems/a5664535-8f7b-53c5-a07e-e943162fc9d6
-- title:
--   Cell: exists cell pt
-- statement:
--   The Cell construction uses the exists cell pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagToroidalEigenFrameComp.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagToroidalEigenFrameComp.lean#L16-L33

import Mathlib
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellOpenLe
import Definitions.hex_8b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameIn
import Definitions.hex_51.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentStructureMapSpecStatement
import Definitions.hex_1c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagToroidalEigenframeOnAffineOpenStatement
import Definitions.hex_d7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagToroidalEigenFrameComp
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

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
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Cell

theorem GlobalTheory.ShFam.Cell.exists_cell_pt : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β} {F : Type} [Field F] {e : F ≃+* c.F} {σ : c.F →+* ℂ} {N : ℕ} {U : Formalism.L2.PjFree.Unf Xo c σ N} (Φ : FlagTor Z e U) (k : U.Comp) {V : (gen Z).Opens} (hV : IsAffineOpen V) {φV : c.F →+* Γ(gen Z, V)} (f₀ : EigFrame Z φV (hV.fromSpec ≫ genι Z)), hV.fromSpec ≫ genStr Z = spMap φV → IsIntegral V.toScheme → ∀ (w : ∀ τ : E →+* ℂ, Equiv.Perm (Fin (Dw.mult τ))) (u : Cell.Coord Dw → Γ((Φ.C k).Y.X, Cell.cellOpen (Φ.C k) hV f₀ w)), Cell.IsCoord (Φ.C k) hV f₀ w u → ∀ y : (Φ.C k).Y.X, y ∈ Cell.cellOpen (Φ.C k) hV f₀ w → ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ V.toScheme) (a : Cell.Coord Dw → Γ(Spec (.of Ω), ⊤)), ∃ p : Spec (.of Ω) ⟶ (Cell.cellOpen (Φ.C k) hV f₀ w).toScheme, p ≫ Cell.cellMap (Φ.C k) hV f₀ w = x ∧ ∀ i, p.appTop (Cell.coordTop (Φ.C k) hV f₀ w u i) = a i := by sorry
