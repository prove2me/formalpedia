-- Prove2me | Theorems.hex_b2.hex_3f.Thm_GlobalTheory_T_definiteQuotientLattice_eq_image_anisotropicPart
-- name    : GlobalTheory.T.definiteQuotientLattice_eq_image_anisotropicPart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:25:07.988948+00:00
-- url     : https://prove2.me/theorems/b23fa8ce-1d7c-5eac-89fe-5f824fb31115
-- title:
--   T: definite Quotient Lattice eq image anisotropic Part
-- statement:
--   The T construction uses the definite Quotient Lattice eq image anisotropic Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteQuotientLatticeEqImageAnisotropicPartStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteQuotientLatticeEqImageAnisotropicPartStatement.lean#L11-L12

import Mathlib
import Definitions.hex_d5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteQuotientLatticeEqImageAnisotropicPart
import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_79.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteQuotientLatticeEqImageAnisotropicPartStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.definiteQuotientLattice_eq_image_anisotropicPart : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (W : Submodule D.host.E (VS D).V) (e : GlobalTheory.RowsOrb.Ub X u ≃ₗ[D.host.E] W), (∀ x : GlobalTheory.RowsOrb.Ub X u, ((e x : W) : (VS D).V) - ((x : GlobalTheory.RowsOrb.Wb X) : (VS D).V) ∈ (GlobalTheory.TypeAsm.F0 X u).X) → ∀ Λ : Submodule (𝓞 D.host.E) (VS D).V, GlobalTheory.DegAsm.lat0 (GlobalTheory.TypeAsm.F0 X u) W.subtype Λ = GlobalTheory.Mass.Transp.img e (GlobalTheory.Mass.latIn (GlobalTheory.RowsOrb.Ub X u) (GlobalTheory.RowsOrb.Lmap X u Λ)) := by sorry
